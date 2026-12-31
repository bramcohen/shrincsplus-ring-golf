"""Count potential alpha-renamings inside tactic proofs on the pruned signer overlay."""
import subprocess
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import re
import string
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from SignerTerminal2752 import read_blobs, WORD

manifest, terminal, names, residual = map(Path, sys.argv[1:5])
for path, digest in [
        (manifest, 'a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce'),
        (terminal, '923ba86ba9394f26957c3773fd09bfa01d680a3fd5483eca8314f0ad3b43ede1'),
        (names, '327ca0f3daa4748a103daec05655318653712703dabecf403faaf94c6268e50d'),
        (residual, 'd0696fd5f37de8b0187e37a05fff3e1d1fe2f034619fbce99885f6bfb15a0b98')]:
    assert sha256(path.read_bytes()).hexdigest() == digest
deleted = {(m, int(j)) for file in [terminal, residual] for line in file.read_text().splitlines()
           if line.startswith('candidate\t') for _, _, m, j, *_ in [line.split()]}
skip = set((HERE / 'SignerBypass2752.txt').read_text().split())
skip.update(['SignLogA5Rows2752', 'Top2752ScanTip', 'Top2752ScanPair', 'Top2752ScanPairIdx',
             'Top2752ScanAnyMode', 'Top2752ScanLoopB', 'SignLowerRange', 'SignLogHeapRange2752'])
rows = {oid: m for line in manifest.read_text().splitlines() for r, m, oid, n in [line.split()]
        if r != 'extra' and m not in skip}
reserved = {n for line in names.read_text().splitlines() if line.startswith('label ')
            for _, m, n, short, count in [line.split()]}
if '--security' in sys.argv:
    folder, report = map(Path, sys.argv[sys.argv.index('--security')+1:][:2])
    assert sha256(report.read_bytes()).hexdigest() == (
        '7eb0f2c48a2ca80e54b9143bbc947a6e4cab41dc2a2fe7b71fc7129abf0a2a86')
    excluded = {row.split()[1] for row in report.read_text().splitlines() if row[0].isdigit()}
    omit = re.compile('FinalP|Product|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|'
                      'Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|'
                      'Interior|Salt|ShrinkTrim|Image|Nonce|Sign|Reader|Security|Keygen|Exact78|Fresh28|'
                      'Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)')
    sizes = folder / 'sizes.tsv'
    assert sha256(sizes.read_bytes()).hexdigest() == (
        '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')
    lengths = {m: int(n) for row in sizes.read_text().splitlines()[1:]
               for m, n, tag in [row.split()] if tag == 'src'}
    changes = folder / 'redirects.tsv'
    assert sha256(changes.read_bytes()).hexdigest() == (
        'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a')
    excluded.update(row.split('\t')[0] for row in changes.read_text().splitlines()[1:])
    rows = {}
    tree = subprocess.check_output(['git', 'ls-tree', '-l', 'cae8a714ff:src'], cwd=HERE.parents[2])
    for line in tree.decode().splitlines():
        meta, file = line.split('\t')
        m = file.removesuffix('.lean')
        if m in excluded or omit.search(m) or m not in lengths:
            continue
        if int(meta.split()[3]) == lengths[m]:
            rows[meta.split()[2]] = m
    deleted = set()
    # Exclude every recognized declaration component from the S name budget.
    for _, src in read_blobs(rows):
        reserved.update(re.findall(
            r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class) (?:[\w'.]+\.)?([\w']+)", src))
binder = re.compile(r"^  (?:(?:have|let|by_cases) ([a-z][A-Za-z0-9_]+)\b|"
                    r"(?:intro|rintro) ([\w' ,⟨⟩]+)$|obtain (⟨[\w' ,⟨⟩]+⟩) :=)", re.M)
token = re.compile(r"(?<![\w'.])([a-z][a-zA-Z0-9_]{2,})(?![\w'])")
head = re.compile(r'^(?:private )?(?:lemma|theorem)\s+')
avoid = {'this', 'that', 'and', 'not', 'fun', 'let', 'have', 'from', 'true', 'false', 'with',
         'show', 'calc', 'simp', 'only', 'cases', 'constructor', 'exact', 'left', 'right',
         'apply', 'intro', 'obtain', 'omega', 'split', 'assumption', 'first', 'repeat',
         'done', 'clear', 'decide', 'revert', 'generalize', 'change', 'refine', 'trivial',
         'use', 'rfl', 'induction', 'refl', 'contradiction', 'skip', 'case', 'rename_i',
         'congr', 'all_goals', 'unfold', 'subst', 'next', 'rename'}
by_kind = Counter()
by_file = Counter()
proposals = 0
for oid, src in read_blobs(rows):
    m = rows[oid]
    lines = src.splitlines(keepends=True)
    used = set(WORD.findall(src))
    # Prefer a fresh one-letter identifier when the whole file leaves one free.
    pool = [c for c in string.ascii_letters if c not in used]
    pool.extend('q'+c for c in string.ascii_letters + string.digits if 'q'+c not in used)
    for i, line in enumerate(lines):
        if not head.match(line) or (m, i+1) in deleted:
            continue
        j = i+1
        while j < len(lines) and (not lines[j].strip() or lines[j].startswith(' ')):
            j += 1
        statement, by, body = ''.join(lines[i:j]).partition(':= by\n')
        if not by or any(marker in statement+body for marker in ['/-', '-/', '"', '`', '«']):
            continue
        body = re.sub(r'--[^\n]*', '', body)
        sites = defaultdict(list)
        for match in binder.finditer(body):
            group = match.lastindex
            for hit in token.finditer(match[group]):
                sites[hit[0]].append((match.start(group)+hit.start(), group))
        if not sites:
            continue
        hits = defaultdict(list)
        for hit in token.finditer(body):
            if hit[0] in sites:
                hits[hit[0]].append(hit.start())
        excluded = avoid | reserved | set(WORD.findall(statement))
        excluded |= set(re.findall(r'\(([a-z]\w*)\s*:=', body))
        fresh = iter(pool)
        for name in sorted(sites, key=lambda w: (-min(8, len(hits[w])), w)):
            pos, kind = sites[name][0]
            if name in excluded or len(sites[name]) != 1 or len(hits[name]) < 2 or hits[name][0] != pos:
                continue
            lab = next(fresh, None)
            if not lab:
                break
            gain = (len(name)-len(lab))*min(8, len(hits[name]))
            by_kind[kind] += gain
            by_file[m] += gain
            proposals += 1
            if '--paths' in sys.argv:
                print('local', m, i+1, name, lab, gain)
print('local', proposals, len(by_file), sorted(by_kind.items()), sum(by_file.values()))
print('largest', by_file.most_common(5))
tail = sum(n for _, n in by_file.most_common()[100:])
print('tail', tail, tail//2)
