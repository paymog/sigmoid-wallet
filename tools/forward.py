"""Forward wallet POSTs from IPv4 loopback to one HTTPS endpoint."""
import argparse
import sys
from http.client import HTTPException, HTTPSConnection
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit

LIMIT = 4 * 1024 * 1024
PATHS = ('/', '/info', '/exchange')


class Forward(BaseHTTPRequestHandler):
    timeout = 10

    def log_message(self, *args):
        pass

    def log_request(self, code, size=None):
        path = getattr(self, 'path', '')
        method = self.command if self.command and self.command.isalpha() else '-'
        print(method, path if path in PATHS else '-', code, file=sys.stderr)

    def do_POST(self):
        if self.path not in PATHS:
            return self.send_error(404)
        if self.headers.get_content_type() != 'application/json':
            return self.send_error(415)
        lengths = self.headers.get_all('Content-Length', [])
        if ('Transfer-Encoding' in self.headers or len(lengths) != 1
                or not lengths[0].isascii() or not lengths[0].isdigit()):
            return self.send_error(400)
        if len(lengths[0]) > 10 or int(lengths[0]) > LIMIT:
            return self.send_error(413)
        size = int(lengths[0])
        body = self.rfile.read(size)
        if len(body) != size:
            return self.send_error(400)

        url = self.server.endpoint
        path = url.path or '/'
        if self.path != '/':
            path = path.rstrip('/') + self.path
        conn = HTTPSConnection(url.hostname, url.port, timeout=self.timeout)
        try:
            conn.request('POST', path + ('?' + url.query if url.query else ''), body,
                         {'Content-Type': 'application/json'})
            reply = conn.getresponse()
            data = reply.read(LIMIT + 1)
            if len(data) > LIMIT or reply.length:
                return self.send_error(502)
        except (OSError, HTTPException):
            return self.send_error(502)
        finally:
            conn.close()
        self.send_response(reply.status)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(data)))
        self.end_headers()
        self.wfile.write(data)


def server(port, endpoint):
    url = urlsplit(endpoint)
    if url.scheme != 'https' or not url.hostname or url.username is not None or url.fragment or url.port == 0:
        raise ValueError('Expected an HTTPS endpoint without credentials or fragment')
    httpd = ThreadingHTTPServer(('127.0.0.1', port), Forward)
    httpd.endpoint = url
    return httpd


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('port', type=int)
    parser.add_argument('endpoint')
    args = parser.parse_args()
    with server(args.port, args.endpoint) as httpd:
        httpd.serve_forever()
