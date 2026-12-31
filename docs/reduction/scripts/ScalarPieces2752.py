"""Regenerate W20 scalar pieces from the frozen original and check exact reassembly."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
BASE = '1c37db3f2295bb15074ce1b23556db22157264b1'
P = 'Uniform2752FinalPProduct'
END = 'end Uniform2754.ChainDetailed.Product\n'
MARK = '/-- 244-bit backward scalar continuation'


def original(path):
    return subprocess.check_output(['git', 'show', BASE+':'+path], cwd=ROOT).decode()


def lean(name):
    return 'src/'+P+name+'.lean'


def module(name, imports, settings, body):
    top = ''.join('import '+P+m+'\n' for m in imports)
    return top+f'\n-- W20 scalar measurement v1 {name}\n'+settings+body+END


def generate():
    out = {}
    children = []
    for suffix in 'CE':
        parent = 'ScalarCells'+suffix
        src = original(lean(parent))
        header, *cells = src.split(MARK)
        assert len(cells) == 8 and src.endswith(END)
        settings = header[header.index('set_option autoImplicit'):]
        imports = ['FullLowV2']
        tails = []
        rejoined = header
        for cell in cells:
            cell = MARK+cell.removesuffix(END)
            key = re.search(r'^def valT_(\d+_\d+) ', cell, re.M)[1]
            name = 'ScalarPiece'+key
            cut = cell.index('noncomputable section')
            core, tail = cell[:cut], cell[cut:]
            assert core.count('decide +kernel') == 14
            assert tail.count('#print axioms') == (2 if key == '8_16' else 3)
            assert tail.rstrip().endswith('\nend')
            assert key not in children
            names = re.findall(r'^theorem (\w+) ', core, re.M)
            assert len(names) == 16 and names[-1] == 'cellScalar_ok_'+key
            probes = ''.join('#print axioms '+n+'\n' for n in names)
            body = core+probes+'\n'
            out[lean(name)] = module(name, ['FullLowDefs', 'Cell'+key+'Defs'], settings, body)
            imports.append(name)
            children.append(key)
            tails.append(tail)
        out[lean(parent)] = module(parent, imports, settings, ''.join(tails))
        actual = out[lean(parent)].split(settings)[1].removesuffix(END)
        sections = actual.split('noncomputable section')
        assert sections[0] == '' and len(sections) == 9
        for name, section in zip(imports[1:], sections[1:], strict=True):
            core = out[lean(name)].split(settings)[1].split('#print axioms')[0]
            rejoined += core+'noncomputable section'+section
        assert rejoined+END == src
    path = lean('ScalarAllV2')
    out[path] = original(path)+'\n-- W20 scalar measurement v1 ScalarAllV2\n'
    lake = original('lakefile.toml')
    anchor = f'  "{P}ScalarV2",\n'
    assert lake.count(anchor) == 1
    added = ''.join(f'  "{P}ScalarPiece{key}",\n' for key in sorted(children))
    out['lakefile.toml'] = lake.replace(anchor, added+anchor)
    return out


def main():
    if not __debug__ or sys.argv[1:] not in (['--write'], ['--check']):
        raise SystemExit('use --write or --check with assertions enabled')
    for path, text in generate().items():
        file = ROOT/path
        if sys.argv[1] == '--write':
            if file.exists() and file.read_text() != text:
                assert file.read_text() == original(path)
            file.write_text(text)
        assert file.read_bytes() == text.encode(), path
        print(sha256(text.encode()).hexdigest(), path)


if __name__ == '__main__':
    main()
