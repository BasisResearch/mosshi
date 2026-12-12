/* The system calls the store shell makes on `.mochi` that Lean's runtime does
   not expose, or not safely (Mochi/Shell/Store.lean, listed in docs/TCB.md).
   Every call here is made again when a signal interrupts it (EINTR), and a write
   continues where a partial write stopped, so a byte is never written twice. */
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/file.h>

static int open_r(const char *p, int flags, int mode) {
  int fd;
  do fd = open(p, flags, mode); while (fd < 0 && errno == EINTR);
  return fd;
}

/* close(2) after EINTR: the descriptor is released (Linux, macOS); not an error. */
static int close_r(int fd) {
  return close(fd) == 0 || errno == EINTR ? 0 : -1;
}

/* The store lock: open `path` (creating it) and take an exclusive flock on it,
   waiting for it if `block`. The descriptor holding the lock; 0xFFFFFFFF if
   another process holds it and `block` is false; 0xFFFFFFFE on another failure.
   (Lean's `Handle.lock`/`tryLock` crash on an EINTR from flock: they build the
   error with no file name.) */
LEAN_EXPORT lean_obj_res mochi_lock_path(b_lean_obj_arg path, uint8_t block, lean_obj_arg w) {
  int fd = open_r(lean_string_cstr(path), O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
  if (fd < 0) return lean_io_result_mk_ok(lean_box_uint32(0xFFFFFFFEu));
  int rc;
  do rc = flock(fd, LOCK_EX | (block ? 0 : LOCK_NB)); while (rc != 0 && errno == EINTR);
  if (rc == 0) return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
  uint32_t r = errno == EWOULDBLOCK ? 0xFFFFFFFFu : 0xFFFFFFFEu;
  close_r(fd);
  return lean_io_result_mk_ok(lean_box_uint32(r));
}

/* Release the store lock taken by `mochi_lock_path`. */
LEAN_EXPORT lean_obj_res mochi_unlock_fd(uint32_t fd, lean_obj_arg w) {
  int rc;
  do rc = flock((int)fd, LOCK_UN); while (rc != 0 && errno == EINTR);
  close_r((int)fd);
  return lean_io_result_mk_ok(lean_box(0));
}

/* Write `data` to `path`: how 0 at offset 0 of an existing file, 1 appended to an
   existing file, 2 as a new (or emptied) file, 3 appended, creating the file.
   0, or the errno of the failure. */
LEAN_EXPORT lean_obj_res mochi_write_path(b_lean_obj_arg path, b_lean_obj_arg data, uint8_t how, lean_obj_arg w) {
  int flags = how == 1 ? (O_WRONLY | O_APPEND) : how == 2 ? (O_WRONLY | O_CREAT | O_TRUNC)
            : how == 3 ? (O_WRONLY | O_APPEND | O_CREAT) : O_WRONLY;
  int fd = open_r(lean_string_cstr(path), flags, 0644);
  if (fd < 0) return lean_io_result_mk_ok(lean_box_uint32((uint32_t)errno));
  const uint8_t *p = lean_sarray_cptr(data);
  size_t n = lean_sarray_size(data);
  int err = 0;
  while (n > 0) {
    ssize_t k = write(fd, p, n);
    if (k < 0) {
      if (errno == EINTR) continue;
      err = errno; break;
    }
    p += k; n -= (size_t)k;
  }
  if (close_r(fd) != 0 && err == 0) err = errno;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)err));
}

/* Make a file or directory durable. On macOS `fsync` does not flush the drive's
   cache; only `fcntl(F_FULLFSYNC)` is a durability barrier, so we require it. */
LEAN_EXPORT lean_obj_res mochi_fsync_path(b_lean_obj_arg path, lean_obj_arg w) {
  int fd = open_r(lean_string_cstr(path), O_RDONLY, 0);
  if (fd < 0) return lean_io_result_mk_ok(lean_box(0));
  int rc;
#ifdef __APPLE__
  do rc = fcntl(fd, F_FULLFSYNC); while (rc != 0 && errno == EINTR);
#else
  do rc = fsync(fd); while (rc != 0 && errno == EINTR);
#endif
  int rc2 = close_r(fd);
  return lean_io_result_mk_ok(lean_box(rc == 0 && rc2 == 0));
}

/* Truncate (or zero-extend) a file to `n` bytes. */
LEAN_EXPORT lean_obj_res mochi_truncate_path(b_lean_obj_arg path, uint64_t n, lean_obj_arg w) {
  int rc;
  do rc = truncate(lean_string_cstr(path), (off_t)n); while (rc != 0 && errno == EINTR);
  return lean_io_result_mk_ok(lean_box(rc == 0));
}

/* Workspaces and build outputs from the per-machine object cache
   (Mochi/Shell/Cas.lean, docs/disk.md). */
#include <errno.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#ifdef __APPLE__
#include <sys/clonefile.h>
#else
#include <sys/ioctl.h>
#include <linux/fs.h>
#endif

/* Make `dst` (which must not exist) a copy-on-write clone of `src`: APFS
   `clonefile`, Linux `FICLONE` (btrfs, XFS). False, leaving no `dst`, where the
   file system cannot clone; the caller then copies. */
LEAN_EXPORT lean_obj_res mochi_clone_file(b_lean_obj_arg src, b_lean_obj_arg dst, lean_obj_arg w) {
  const char *s = lean_string_cstr(src), *d = lean_string_cstr(dst);
#ifdef __APPLE__
  int ok = clonefile(s, d, CLONE_NOFOLLOW) == 0;
#else
  int ok = 0;
  int in = open(s, O_RDONLY);
  if (in >= 0) {
    int out = open(d, O_WRONLY | O_CREAT | O_EXCL, 0644);
    if (out >= 0) {
      ok = ioctl(out, FICLONE, in) == 0;
      if (close(out) != 0) ok = 0;
      if (!ok) unlink(d);
    }
    close(in);
  }
#endif
  return lean_io_result_mk_ok(lean_box(ok));
}

/* A hard link `dst` to `src` (`dst` must not exist). */
LEAN_EXPORT lean_obj_res mochi_link_file(b_lean_obj_arg src, b_lean_obj_arg dst, lean_obj_arg w) {
  int ok = link(lean_string_cstr(src), lean_string_cstr(dst)) == 0;
  return lean_io_result_mk_ok(lean_box(ok));
}

/* Bytes available to an unprivileged user on the file system holding `path`
   (0 if it cannot be read). */
LEAN_EXPORT lean_obj_res mochi_free_bytes(b_lean_obj_arg path, lean_obj_arg w) {
  struct statvfs st;
  uint64_t n = 0;
  if (statvfs(lean_string_cstr(path), &st) == 0) n = (uint64_t)st.f_bavail * (uint64_t)st.f_frsize;
  return lean_io_result_mk_ok(lean_box_uint64(n));
}
