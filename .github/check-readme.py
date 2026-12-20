from collections import Counter
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

from markdown_it import MarkdownIt


readme = Path('README.md')
if readme.is_symlink() or not readme.is_file():
    raise SystemExit('Expected README.md to be a regular file')

source = readme.read_text(encoding='utf-8')
markdown = MarkdownIt().enable('table')
tokens = markdown.parse(source)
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

definitions = {}
references = 0
for doc in (Path('PAYMENTS.md'), Path('VERIFICATION.md')):
    for token in markdown.parse(doc.read_text(encoding='utf-8')):
        if token.type != 'inline':
            continue
        location = f'{doc}:{token.map[0] + 1}'
        for child in token.children:
            if child.type in ('link_open', 'image'):
                target = child.attrGet('href' if child.type == 'link_open' else 'src')
                url = urlsplit(target)
                if url.scheme or url.netloc:
                    continue
                path = Path(unquote(url.path)) if url.path else doc
                if not target or path.is_absolute() or '..' in path.parts or not path.is_file():
                    errors.append(f'{location}: invalid link: {target}')
            elif child.type == 'code_inline':
                ref = re.fullmatch(r'([\w./-]+\.bend):(.*)', child.content)
                if not ref:
                    continue
                references += 1
                path = Path(ref[1])
                name = ref[2]
                if name.isdecimal():
                    errors.append(f'{location}: use a definition instead of a line number: {child.content}')
                elif path.is_absolute() or '..' in path.parts or not path.is_file():
                    errors.append(f'{location}: missing source file: {path}')
                else:
                    if path not in definitions:
                        definitions[path] = set(re.findall(
                            r'^(?:def|type)[ \t]+([\w.]+)(?=[\s({])', path.read_text(encoding='utf-8'), re.M))
                    if name not in definitions[path]:
                        errors.append(f'{location}: unknown definition: {child.content}')

if errors:
    raise SystemExit('\n'.join(errors))
print(f'Checked {len(anchors)} headings and {len(links)} links (external URLs checked for syntax only)')
print(f'Checked {references} source references and local links in PAYMENTS.md and VERIFICATION.md')
