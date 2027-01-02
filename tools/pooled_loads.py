"""Read decimal and base-89 numerals from Alias29Pooled.bank."""
import re


def _pooled_nat(token):
    if re.fullmatch(r"[0-9]+", token):
        return int(token)
    match = re.fullmatch(r'\(eval% B "([^"]+)"\)', token)
    if not match:
        raise ValueError(f"unexpected pooled numeral: {token!r}")
    # Alias29Pooled.B uses printable ASCII from # to ~ except comma, hyphen and backslash.
    value = 0
    for char in match[1]:
        if not "#" <= char <= "~" or char in ",-\\":
            raise ValueError(f"invalid pooled digit: {char!r}")
        n = ord(char)
        value = value * 89 + n - (35 if n < 44 else 37 if n < 92 else 38)
    return value


def read_bank(source, t):
    rows = re.findall(rf"^ *if k = {t} then \[(.*)\] else *$", source, flags=re.MULTILINE)
    if len(rows) != 1:
        raise ValueError(f"expected one pooled bank for t={t}")
    values = [_pooled_nat(token.strip()) for token in rows[0].split(",")]
    if len(values) < 29 or values[0] != 0:
        raise ValueError(f"expected leading zero and loads 1–28 for t={t}")
    return values
