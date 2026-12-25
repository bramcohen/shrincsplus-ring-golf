"""Qualify `route` and `base` in generated modules.

Both names also exist in enclosing namespaces of the generated modules
(`Paired.route`, `Paired.base`, ...), and those win over names brought in by
`open`, so dot notation such as `route.jobs` fails. Each use is written with the
module that defines it. The rewrite is idempotent.
"""
import re

OPEN = re.compile(r"^open (N\d+L\d)(?: (N\d+L\dU\d+))?[ \t]*$", re.M)
SPACE = re.compile(r"^namespace [\w.]*\.Sat\.(\w+)[ \t]*$", re.M)


def qualify(text):
    m = OPEN.search(text)
    if not m:
        return text
    common, base = m.group(1), m.group(2)
    if base is None:
        own = SPACE.search(text)
        if not own or not re.search(r"^def base\b", text, re.M):
            base = None
        else:
            base = own.group(1)
    start = m.end()
    head, body = text[:start], text[start:]
    body = re.sub(r"(?<![.\w])route\b", f"{common}.route", body)
    if base:
        body = re.sub(r"(?<![.\w])(?<!def )base\b", f"{base}.base", body)
    return head + body
