/* The Cove link's C shim (D6): pty creation, raw termios, Unix sockets, and
   reading/writing/closing the descriptors they return. Nothing else; each
   function has a one-line contract in docs/TCB.md ("mosshi") and is
   exercised by spec/LinkShimTest.lean. Every call is made again on EINTR.
   Errors come back as Lean IO errors (errno). Every descriptor is close-on-exec
   except the pty's slave in the child, where it becomes stdin/out/err. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <termios.h>
#include <unistd.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <netinet/in.h>
#include <poll.h>
#if defined(__APPLE__)
#include <util.h>
#endif

/* An IO error from errno. Never a NULL name: Lean's decoder dereferences it
   for some errnos (ENOENT, EACCES, ...). */
static lean_obj_res io_errno_at(const char *what) {
  int e = errno;
  return lean_io_result_mk_error(lean_decode_io_error(e, lean_mk_string(what)));
}
#define io_errno() io_errno_at(__func__)

static int cloexec(int fd) {
  int f = fcntl(fd, F_GETFD);
  return f < 0 ? -1 : fcntl(fd, F_SETFD, f | FD_CLOEXEC);
}

/* Build a NULL-terminated char*[] from an Array String (strings stay owned by Lean). */
static char **cstrs(b_lean_obj_arg arr) {
  size_t n = lean_array_size(arr);
  char **v = calloc(n + 1, sizeof(char *));
  if (!v) return NULL;
  for (size_t i = 0; i < n; i++) v[i] = (char *)lean_string_cstr(lean_array_get_core(arr, i));
  return v;
}

/* cove_pty_spawn: a new pty of rows x cols; the child runs argv in cwd with
   the inherited environment (or exactly env, if it is not empty), as a session leader whose controlling terminal is the pty.
   Returns (master fd << 32) | pid once the child has exec'd; an exec failure
   (e.g. no such program) is an error, with the child reaped. */
LEAN_EXPORT lean_obj_res cove_pty_spawn(b_lean_obj_arg argv, b_lean_obj_arg cwd, b_lean_obj_arg env,
                                        uint16_t rows, uint16_t cols, lean_obj_arg w) {
  if (lean_array_size(argv) == 0) { errno = EINVAL; return io_errno(); }
  int m = posix_openpt(O_RDWR | O_NOCTTY);
  if (m < 0) return io_errno();
  if (grantpt(m) != 0 || unlockpt(m) != 0 || cloexec(m) != 0) { int e = errno; close(m); errno = e; return io_errno(); }
  char *sname = ptsname(m);
  if (!sname) { int e = errno; close(m); errno = e; return io_errno(); }
  char slave[256];
  strncpy(slave, sname, sizeof slave - 1); slave[sizeof slave - 1] = 0;
  struct winsize ws = { .ws_row = rows, .ws_col = cols };
  ioctl(m, TIOCSWINSZ, &ws);
  char **av = cstrs(argv), **ev = cstrs(env);
  if (!av || !ev) { free(av); free(ev); close(m); errno = ENOMEM; return io_errno(); }
  const char *dir = lean_string_cstr(cwd);
  /* A close-on-exec pipe: the parent returns only once the child has set up the
     pty and exec'd (or failed: it writes its errno). */
  int sync[2];
  if (pipe(sync) != 0 || cloexec(sync[0]) != 0 || cloexec(sync[1]) != 0) {
    int e = errno; free(av); free(ev); close(m); errno = e; return io_errno();
  }
  pid_t pid = fork();
  if (pid < 0) { int e = errno; free(av); free(ev); close(m); close(sync[0]); close(sync[1]); errno = e; return io_errno(); }
  if (pid == 0) {
    /* The child: only async-signal-safe calls until exec. */
    close(sync[0]);
    setsid();
    int s = open(slave, O_RDWR);
    if (s < 0) { int e = errno; (void)!write(sync[1], &e, sizeof e); _exit(126); }
#ifdef TIOCSCTTY
    ioctl(s, TIOCSCTTY, 0);
#endif
    ioctl(s, TIOCSWINSZ, &ws);   /* again on the slave: macOS can lose it set before the open */
    dup2(s, 0); dup2(s, 1); dup2(s, 2);
    if (s > 2) close(s);
    if (dir[0] && chdir(dir) != 0) { int e = errno; (void)!write(sync[1], &e, sizeof e); _exit(126); }
    signal(SIGPIPE, SIG_DFL);
    extern char **environ;
    if (ev[0]) environ = ev;
    execvp(av[0], av);
    { int e = errno; (void)!write(sync[1], &e, sizeof e); }
    _exit(127);
  }
  char av0[256];
  strncpy(av0, av[0], sizeof av0 - 1); av0[sizeof av0 - 1] = 0;
  free(av); free(ev);
  close(sync[1]);
  int cerr = 0;
  ssize_t k;
  do k = read(sync[0], &cerr, sizeof cerr); while (k < 0 && errno == EINTR);
  close(sync[0]);
  if (k == (ssize_t)sizeof cerr) {
    int st; while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    close(m); errno = cerr; return io_errno_at(av0);
  }
  return lean_io_result_mk_ok(lean_box_uint64(((uint64_t)(uint32_t)m << 32) | (uint32_t)pid));
}

/* cove_pty_resize: set the pty's window size (the child gets SIGWINCH); on the slave if the master refuses. */
LEAN_EXPORT lean_obj_res cove_pty_resize(uint32_t fd, uint16_t rows, uint16_t cols, lean_obj_arg w) {
  struct winsize ws = { .ws_row = rows, .ws_col = cols };
  if (ioctl((int)fd, TIOCSWINSZ, &ws) == 0) return lean_io_result_mk_ok(lean_box(0));
  /* macOS refuses it on the master (ENOTTY): set it on the slave, opened by name. */
  char *name = ptsname((int)fd);
  if (!name) return io_errno();
  int s;
  do s = open(name, O_RDWR | O_NOCTTY | O_CLOEXEC); while (s < 0 && errno == EINTR);
  if (s < 0) return io_errno();
  int r = ioctl(s, TIOCSWINSZ, &ws);
  int e = errno;
  close(s);
  if (r != 0) { errno = e; return io_errno(); }
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_pty_wait: the pty child's status: -1 while it runs (block = 0), else
   its exit code, or 128 + the signal that killed it. */
LEAN_EXPORT lean_obj_res cove_pty_wait(uint32_t pid, uint8_t block, lean_obj_arg w) {
  int st, r;
  do r = waitpid((pid_t)pid, &st, block ? 0 : WNOHANG); while (r < 0 && errno == EINTR);
  if (r < 0) return io_errno();
  if (r == 0) return lean_io_result_mk_ok(lean_box_uint32((uint32_t)-1));
  int code = WIFEXITED(st) ? WEXITSTATUS(st) : WIFSIGNALED(st) ? 128 + WTERMSIG(st) : 255;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)code));
}

/* cove_fd_read: up to n bytes; empty at end of file (EIO on a pty master
   whose child is gone counts as end of file). */
LEAN_EXPORT lean_obj_res cove_fd_read(uint32_t fd, uint32_t n, lean_obj_arg w) {
  lean_object *b = lean_alloc_sarray(1, 0, n);
  ssize_t k;
  do k = read((int)fd, lean_sarray_cptr(b), n); while (k < 0 && errno == EINTR);
  if (k < 0) {
    if (errno == EIO) k = 0;
    else { int e = errno; lean_dec(b); errno = e; return io_errno(); }
  }
  lean_sarray_set_size(b, (size_t)k);
  return lean_io_result_mk_ok(b);
}

/* cove_fd_write: all of data (a partial write continues after what it wrote). */
LEAN_EXPORT lean_obj_res cove_fd_write(uint32_t fd, b_lean_obj_arg data, lean_obj_arg w) {
  const uint8_t *p = lean_sarray_cptr(data);
  size_t n = lean_sarray_size(data);
  while (n > 0) {
    ssize_t k = write((int)fd, p, n);
    if (k < 0) { if (errno == EINTR) continue; return io_errno(); }
    p += k; n -= (size_t)k;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_fd_close: close a descriptor from this shim (EINTR is not retried: the descriptor is released). */
LEAN_EXPORT lean_obj_res cove_fd_close(uint32_t fd, lean_obj_arg w) {
  close((int)fd);
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_fd_shutdown: shutdown(SHUT_RDWR) on a socket, which wakes a thread
   blocked reading it (it reads end of file) without releasing the descriptor:
   the reader's owner closes it, so the number is never reused under the reader.
   Not a socket or not connected (ENOTSOCK, ENOTCONN) is not an error. */
LEAN_EXPORT lean_obj_res cove_fd_shutdown(uint32_t fd, lean_obj_arg w) {
  if (shutdown((int)fd, SHUT_RDWR) != 0 && errno != ENOTCONN && errno != ENOTSOCK) return io_errno();
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_term_raw: put the terminal on fd in raw mode; returns the previous settings to restore. */
LEAN_EXPORT lean_obj_res cove_term_raw(uint32_t fd, lean_obj_arg w) {
  struct termios t;
  if (tcgetattr((int)fd, &t) != 0) return io_errno();
  lean_object *saved = lean_alloc_sarray(1, sizeof t, sizeof t);
  memcpy(lean_sarray_cptr(saved), &t, sizeof t);
  cfmakeraw(&t);
  int r;
  do r = tcsetattr((int)fd, TCSAFLUSH, &t); while (r != 0 && errno == EINTR);
  if (r != 0) { int e = errno; lean_dec(saved); errno = e; return io_errno(); }
  return lean_io_result_mk_ok(saved);
}

/* cove_term_restore: put back settings from cove_term_raw. */
LEAN_EXPORT lean_obj_res cove_term_restore(uint32_t fd, b_lean_obj_arg saved, lean_obj_arg w) {
  struct termios t;
  if (lean_sarray_size(saved) != sizeof t) { errno = EINVAL; return io_errno(); }
  memcpy(&t, lean_sarray_cptr(saved), sizeof t);
  int r;
  do r = tcsetattr((int)fd, TCSAFLUSH, &t); while (r != 0 && errno == EINTR);
  if (r != 0) return io_errno();
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_term_size: the terminal's size on fd, as (rows << 16) | cols. */
LEAN_EXPORT lean_obj_res cove_term_size(uint32_t fd, lean_obj_arg w) {
  struct winsize ws;
  if (ioctl((int)fd, TIOCGWINSZ, &ws) != 0) return io_errno();
  return lean_io_result_mk_ok(lean_box_uint32(((uint32_t)ws.ws_row << 16) | ws.ws_col));
}

static int unix_addr(const char *path, struct sockaddr_un *a) {
  memset(a, 0, sizeof *a);
  a->sun_family = AF_UNIX;
  if (strlen(path) >= sizeof a->sun_path) { errno = ENAMETOOLONG; return -1; }
  strcpy(a->sun_path, path);
  return 0;
}

/* cove_unix_listen: a listening Unix socket at path (a stale file there is
   replaced), readable and writable by its owner only (0600). */
LEAN_EXPORT lean_obj_res cove_unix_listen(b_lean_obj_arg path, lean_obj_arg w) {
  struct sockaddr_un a;
  const char *p = lean_string_cstr(path);
  if (unix_addr(p, &a) != 0) return io_errno_at(p);
  int s = socket(AF_UNIX, SOCK_STREAM, 0);
  if (s < 0) return io_errno();
  cloexec(s);
  unlink(p);
  mode_t old = umask(077);
  int r = bind(s, (struct sockaddr *)&a, sizeof a);
  umask(old);
  if (r != 0 || chmod(p, 0600) != 0 || listen(s, 16) != 0) { int e = errno; close(s); errno = e; return io_errno_at(p); }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)s));
}

/* cove_unix_accept: the next connection, as (fd << 32) | the peer's uid. */
LEAN_EXPORT lean_obj_res cove_unix_accept(uint32_t s, lean_obj_arg w) {
  int c;
  do c = accept((int)s, NULL, NULL); while (c < 0 && errno == EINTR);
  if (c < 0) return io_errno();
  cloexec(c);
  uid_t uid;
#if defined(__APPLE__)
  gid_t gid;
  if (getpeereid(c, &uid, &gid) != 0) { int e = errno; close(c); errno = e; return io_errno(); }
#else
  struct ucred cr; socklen_t len = sizeof cr;
  if (getsockopt(c, SOL_SOCKET, SO_PEERCRED, &cr, &len) != 0) { int e = errno; close(c); errno = e; return io_errno(); }
  uid = cr.uid;
#endif
  return lean_io_result_mk_ok(lean_box_uint64(((uint64_t)(uint32_t)c << 32) | (uint32_t)uid));
}

/* cove_unix_connect: connect to the Unix socket at path. */
LEAN_EXPORT lean_obj_res cove_unix_connect(b_lean_obj_arg path, lean_obj_arg w) {
  struct sockaddr_un a;
  if (unix_addr(lean_string_cstr(path), &a) != 0) return io_errno();
  int s = socket(AF_UNIX, SOCK_STREAM, 0);
  if (s < 0) return io_errno();
  cloexec(s);
  int r;
  do r = connect(s, (struct sockaddr *)&a, sizeof a); while (r != 0 && errno == EINTR);
  if (r != 0) { int e = errno; close(s); errno = e; return io_errno_at(lean_string_cstr(path)); }
#ifdef SO_NOSIGPIPE
  int one = 1; setsockopt(s, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)s));
}

/* UDP datagram sockets (the link's carrier; D6 extended, docs/TCB.md). Each
   call blocks in the calling thread, so a datagram costs one system call and
   no hand-off to an event loop. Addresses are IPv4, packed big-endian. */

/* cove_udp_bind: a UDP socket (close-on-exec) bound to ip:port (port 0: any). */
LEAN_EXPORT lean_obj_res cove_udp_bind(uint32_t ip, uint16_t port, lean_obj_arg w) {
  int s = socket(AF_INET, SOCK_DGRAM, 0);
  if (s < 0) return io_errno();
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
#if defined(__APPLE__)
  a.sin_len = sizeof a;
#endif
  a.sin_family = AF_INET;
  a.sin_port = htons(port);
  a.sin_addr.s_addr = htonl(ip);
  if (cloexec(s) != 0 || bind(s, (struct sockaddr *)&a, sizeof a) != 0) { int e = errno; close(s); errno = e; return io_errno(); }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)s));
}

/* cove_udp_send: one datagram of all of data to ip:port. */
LEAN_EXPORT lean_obj_res cove_udp_send(uint32_t fd, uint32_t ip, uint16_t port, b_lean_obj_arg data, lean_obj_arg w) {
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
#if defined(__APPLE__)
  a.sin_len = sizeof a;
#endif
  a.sin_family = AF_INET;
  a.sin_port = htons(port);
  a.sin_addr.s_addr = htonl(ip);
  ssize_t k;
  do k = sendto((int)fd, lean_sarray_cptr(data), lean_sarray_size(data), 0, (struct sockaddr *)&a, sizeof a);
  while (k < 0 && errno == EINTR);
  if (k < 0) return io_errno();
  return lean_io_result_mk_ok(lean_box(0));
}

/* cove_udp_recv: the next datagram (at most n bytes; a longer one is cut),
   after 6 bytes that say who sent it: the IPv4 address (4) and the port (2),
   big-endian. Blocks until one arrives. */
LEAN_EXPORT lean_obj_res cove_udp_recv(uint32_t fd, uint32_t n, lean_obj_arg w) {
  lean_object *out = lean_alloc_sarray(1, 0, (size_t)n + 6);
  uint8_t *p = lean_sarray_cptr(out);
  struct sockaddr_in a;
  socklen_t len;
  ssize_t k;
  do { len = sizeof a; k = recvfrom((int)fd, p + 6, n, 0, (struct sockaddr *)&a, &len); } while (k < 0 && errno == EINTR);
  if (k < 0) { int e = errno; lean_dec(out); errno = e; return io_errno(); }
  uint32_t ip = ntohl(a.sin_addr.s_addr);
  uint16_t port = ntohs(a.sin_port);
  p[0] = ip >> 24; p[1] = ip >> 16; p[2] = ip >> 8; p[3] = ip;
  p[4] = port >> 8; p[5] = port;
  lean_to_sarray(out)->m_size = (size_t)k + 6;
  return lean_io_result_mk_ok(out);
}

/* cove_fd_write_some: as much of data from off as a socket takes now without
   blocking; returns how many bytes (0 if it is full). On macOS a Unix stream
   send with MSG_DONTWAIT still blocks when the data is larger than the room
   (measured), so there it sends only when poll reports room, and at most the
   socket's send low-water mark (POLLOUT means at least that much is free). */
LEAN_EXPORT lean_obj_res cove_fd_write_some(uint32_t fd, b_lean_obj_arg data, uint32_t off, lean_obj_arg w) {
  size_t n = lean_sarray_size(data);
  if (off >= n) return lean_io_result_mk_ok(lean_box_uint32(0));
  size_t len = n - off;
#if defined(__APPLE__)
  struct pollfd pf = { .fd = (int)fd, .events = POLLOUT };
  int r;
  do r = poll(&pf, 1, 0); while (r < 0 && errno == EINTR);
  if (r < 0) return io_errno();
  if (r == 0 || !(pf.revents & POLLOUT)) {
    if (pf.revents & (POLLERR | POLLHUP | POLLNVAL)) { errno = EPIPE; return io_errno(); }
    return lean_io_result_mk_ok(lean_box_uint32(0));
  }
  int lowat = 0; socklen_t ll = sizeof lowat;
  if (getsockopt((int)fd, SOL_SOCKET, SO_SNDLOWAT, &lowat, &ll) != 0 || lowat < 1) lowat = 1;
  if (len > (size_t)lowat) len = (size_t)lowat;
#endif
#if defined(MSG_NOSIGNAL)
  int flags = MSG_DONTWAIT | MSG_NOSIGNAL;
#else
  int flags = MSG_DONTWAIT;
#endif
  ssize_t k;
  do k = send((int)fd, lean_sarray_cptr(data) + off, len, flags); while (k < 0 && errno == EINTR);
  if (k < 0) {
    if (errno == EAGAIN || errno == EWOULDBLOCK) return lean_io_result_mk_ok(lean_box_uint32(0));
    return io_errno();
  }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)k));
}

/* cove_pipe: a pipe, both ends close-on-exec, as (read end << 32) | write end. */
LEAN_EXPORT lean_obj_res cove_pipe(lean_obj_arg w) {
  int p[2];
  if (pipe(p) != 0) return io_errno();
  if (cloexec(p[0]) != 0 || cloexec(p[1]) != 0) { int e = errno; close(p[0]); close(p[1]); errno = e; return io_errno(); }
  return lean_io_result_mk_ok(lean_box_uint64(((uint64_t)(uint32_t)p[0] << 32) | (uint32_t)p[1]));
}

/* cove_poll: wait until one of fds (uint32 each, little-endian) is readable,
   at end of file or in error, for at most timeout ms (0xFFFFFFFF: no limit).
   Returns one byte per descriptor: 1 if it is, else 0. */
LEAN_EXPORT lean_obj_res cove_poll(b_lean_obj_arg fds, uint32_t timeout, lean_obj_arg w) {
  size_t n = lean_sarray_size(fds) / 4;
  struct pollfd *p = calloc(n ? n : 1, sizeof *p);
  if (!p) { errno = ENOMEM; return io_errno(); }
  const uint8_t *b = lean_sarray_cptr(fds);
  for (size_t i = 0; i < n; i++) {
    p[i].fd = (int)((uint32_t)b[4*i] | (uint32_t)b[4*i+1] << 8 | (uint32_t)b[4*i+2] << 16 | (uint32_t)b[4*i+3] << 24);
    p[i].events = POLLIN;
  }
  int r;
  do r = poll(p, (nfds_t)n, timeout == 0xFFFFFFFFu ? -1 : (int)timeout); while (r < 0 && errno == EINTR);
  if (r < 0) { int e = errno; free(p); errno = e; return io_errno(); }
  lean_object *out = lean_alloc_sarray(1, n, n);
  uint8_t *o = lean_sarray_cptr(out);
  for (size_t i = 0; i < n; i++) o[i] = (p[i].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) ? 1 : 0;
  free(p);
  return lean_io_result_mk_ok(out);
}
