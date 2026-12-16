from collections import Counter
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

from markdown_it import MarkdownIt


readme = Path('README.md')
if readme.is_symlink() or not readme.is_file():
    raise SystemExit('Expected README.md to be a regular file')

source = readme.read_text(encoding='utf-8')
tokens = MarkdownIt().enable('table').parse(source)
lines = source.splitlines()
if not tokens or tokens[0].tag != 'h1':
    raise SystemExit('Start README.md with a title')

anchors = set()
counts = Counter()
links = []
for i, token in enumerate(tokens):
    if token.type == 'heading_open':
        text = ''.join(t.content for t in tokens[i + 1].children)
        slug = re.sub(r'[^\w -]', '', text.lower()).replace(' ', '-')
        anchors.add(f'{slug}-{counts[slug]}' if counts[slug] else slug)
        counts[slug] += 1
    elif token.type == 'inline':
        for child in token.children:
            if child.type in ('link_open', 'image'):
                links.append((token.map[0] + 1, child.attrGet('href' if child.type == 'link_open' else 'src')))
    elif token.type == 'fence':
        last = token.map[1] - 1
        closing = lines[last].strip()
        if last == token.map[0] or len(closing) < len(token.markup) or closing.strip(token.markup[0]):
            raise SystemExit(f'Unclosed code block at line {token.map[0] + 1}')

errors = []
for line, target in links:
    url = urlsplit(target)
    if url.scheme in ('https', 'http') and url.hostname:
        continue
    path = Path(unquote(url.path)) if url.path else readme
    if (not target or url.scheme or url.netloc or path.is_absolute() or '..' in path.parts
            or not path.exists() or (path == readme and url.fragment and unquote(url.fragment) not in anchors)):
        errors.append(f'README.md:{line}: invalid link: {target}')
if errors:
    raise SystemExit('\n'.join(errors))
print(f'Checked {len(anchors)} headings and {len(links)} links (external URLs checked for syntax only)')
