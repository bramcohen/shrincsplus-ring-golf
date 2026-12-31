"""Compare the two prefix imports using source text in a pinned local Git tree."""
from functools import lru_cache
import hashlib
import re
import subprocess

ref = '339386afd172a8757d2d44c12a1465f0d8a734ff'
p = 'Uniform2754ChainRadiusProofJointShift'
cell = 'Uniform2754ChainPrefixProofCell'
callers = {p+'BroadKernel', p+'ModeKernel'}
roots = ['RetainWalkInputs2752', 'Uniform2752WalkGuardGrid', 'Uniform2752RetainAssembly',
         'Uniform2752RetainFeeGrid', 'Uniform2752RetainPairPrices',
         'SecurityBands2752', 'SecurityClose2752']


def run(reader):
    objects = {line.split()[3][4:-5]: line.split()[2]
               for line in subprocess.check_output(['git','ls-tree','-r',ref,'src/']).splitlines()
               if line.endswith(b'.lean')}
    sizes = {}

    @lru_cache(None)
    def deps(m):
        oid = objects.get(m.encode())
        if not oid:
            return ()
        reader.stdin.write(oid+b'\n')
        reader.stdin.flush()
        sizes[m] = int(reader.stdout.readline().split()[2])
        data = reader.stdout.read(sizes[m])
        assert reader.stdout.read(1) == b'\n'
        return re.findall(r'(?m)^import (\w+)', data.decode())

    def close(start, edited):
        todo = list(start)
        result = set()
        while todo:
            m = todo.pop()
            if m in result:
                continue
            result.add(m)
            for d in deps(m):
                if edited and m in callers and d == cell:
                    continue
                todo.append(d)
        return result

    for m in sorted(callers):
        assert cell in deps(m)
        assert {'Alias29Radix', 'Alias29ContactsPairRankBits', 'Alias29ContactsPairGatherRead',
                'Alias29ContactsPairGatherEval', 'Alias29ContactsPairInteger', p+'PolyMode'} <= close([m], True)
    for scope in [roots[:1], roots[1:2], roots, roots[-2:]]:
        cut = close(scope, False) - close(scope, True)
        digest = hashlib.sha256(''.join(m+'\n' for m in sorted(cut)).encode()).hexdigest()
        print(scope[0],len(scope),len(cut),sum(sizes.get(m,0) for m in cut),digest)
        print('absent', sorted(cut - sizes.keys()))
    reader.stdin.close()


if __name__ == '__main__':
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        run(proc)
