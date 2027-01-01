"""Count substitution bytes for literal FastRows proofs without editing Lean."""
import re
import subprocess


def read(name):
    path = '339386afd:src/Alias29' + name + 'RowsProof.lean'
    return subprocess.check_output(['git', 'show', path]).decode()


def main():
    total = 0
    for family in ['Fast', 'Mark']:
        body = read(family)
        names = re.findall(r'^def form_(\w+) ', body, re.M)
        delta = 0
        for n in names:
            left = body.index('def form_' + n + ' ')
            tag = 'theorem ' + n + '_ok '
            middle = body.index(tag, left)
            last = '  exact model_' + n + ' cnt b v x y z w'
            end = body.index(last, middle) + len(last)
            assert body.count('form_' + n + ' ') == 3
            assert body.count('model_' + n + ' ') == 2
            head = body[middle:body.index(':= by', middle)]
            arg = head.split('fastList b v x y z w ')[1].strip()
            new = head + ':=\n  foldFast_eq b v x y z w ' + arg
            delta += len(body[left:end].encode()) - len(new.encode())
        print(family, len(names), delta)
        total += delta
    print('Before shared proof and reserve', total)


if __name__ == '__main__':
    main()
