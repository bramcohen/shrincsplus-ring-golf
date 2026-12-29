"""Emit checked D1 book modules in a fresh directory, or compare them in src."""
import argparse
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
import d1_mixed_generate as batch
import d1_tariffs as tariffs


def checked_source(source, amounts=None):
    """Use Mathlib's quotation of proposed data, retaining every segment proof."""
    source = source.replace("import Lean.Elab.Term", "import Mathlib.Tactic.Eval")
    source = source.replace("\nopen Lean\n", "\n")
    source, n = re.subn(
        r'[^\n]*"frames\w+" : term => do\n  return toExpr \((proposals [^\n]+)\)\n'
        r'def samples : List Frame := frames\w+',
        r'def samples : List Frame := eval% \1', source)
    assert n == source.count("eval%") == 2
    if amounts is not None:
        source, n = re.subn(
            r'[^\n]*"numbers\w+" : term => do\n  return toExpr totals\n'
            r'def output : List Nat := numbers\w+',
            f'def output : List Nat := {amounts}', source)
        assert n == 1
    assert "return toExpr" not in source
    return source.rstrip()+"\n"


def sources():
    for row in batch.MIXED.splitlines():
        length, age, cap, price, total = map(int, row.split())
        key = f'D1Mixed{length}M{age}C{cap}P{price}'
        yield key, checked_source(batch.mixed(key, length, age, cap, price, total))
    plain = {}
    for row in tariffs.PLAIN.splitlines():
        *params, amount = map(int, row.split())
        plain[tuple(params)] = amount
    for length, price, bits, caps in batch.SCALAR:
        key = f'D1Plain{length}P{price}'
        params = (key, length, price, [(1, c) for c in caps], bits, bits+2,
                  29, 2048-length, 270000000)
        amounts = [plain.pop((length, age, cap, price, bits)) for cap in caps for age in (0, 1)]
        yield key, checked_source(batch.scalar(*params), amounts)
        yield key+'Link', ('import Uniform2754IncompleteSideBatchTotal\n'
                           'import Uniform2754IncompleteSideCertificate\n'
                           f'import {key}\n'+batch.bridge(*params).rstrip()+'\n')
    assert not plain
    with TemporaryDirectory() as tmp:
        for key in batch.write_links(Path(tmp)):
            yield key, (Path(tmp)/(key+'.lean')).read_text()
    yield 'D1PriceProof', tariffs.proof()+'\n'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    out = parser.parse_args().output
    if out:
        out.mkdir()
    modules = dict(sources())
    assert len(modules) == 101
    for name, text in modules.items():
        file = (out or ROOT/'src')/(name+'.lean')
        if out:
            file.write_text(text, encoding='utf-8')
        elif file.read_bytes() != text.encode():
            raise ValueError(f'{file} differs')
    print(len(modules), 'proof modules, bytes', sum(len(s.encode()) for s in modules.values()))
