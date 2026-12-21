"""Connect sheet and allocation certificates to Good and Projected."""
import argparse
from pathlib import Path

from terminal import SPACE
from vectors import BASE, NS, TIERS, VECTORS

FOLD = NS + '.Forest.Fold'
OPTIONS = """set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option Elab.async false"""


def module(dest, name, imports, parts):
    pre = ''.join(f'import {BASE}{i}\n' for i in imports)
    text = pre + '\n' + '\n\n'.join(parts) + '\n'
    (dest / f'{BASE}{name}.lean').write_text(text)


def allocations(dest):
    imports = ['RoundTerminal', 'GapVectors']
    imports += [f'RoundData{q}B{s}' for q, s in VECTORS if s != 36]
    body = [f'namespace {SPACE}\nopen Forest.Fold\n{OPTIONS}', """
noncomputable def allocation (E : Sheet) (xs : List Nat) (q : Nat) :=
  sweep (fun n => Nat.ble (addN (fun k => Nat.mul (ch n k) (E k (n-k))) (n+1))
    (xs.getD n 0)) (q+1)

theorem allocated {E : Sheet} {xs : List Nat} {q : Nat}
    (h : allocation E xs q = true) : ∀ i, i ≤ q → alloc E i ≤ xs.getD i 0 := by
  intro i e
  have p := Nat.le_of_ble_eq_true (swept h i (Nat.lt_succ_of_le e))
  simp only [addNEq, chEq] at p
  exact p""".strip()]
    for q, s in VECTORS:
        key = f'{q}B{s}'
        source = 'fee36' if s == 36 else f'fee{key}'
        body.append(f"""theorem end{key} : ∀ i, i ≤ {q} → alloc {source} i ≤ xs{key}.getD i 0 :=
  allocated (by decide +kernel)""")
    body.append(f'end {SPACE}')
    module(dest, 'RoundAlloc', imports, body)


def goals(dest):
    imports = ['RoundJoin']
    imports += [f'RoundProof{q}B{s}' for q, s in VECTORS if s != 36]
    body = [f'namespace {SPACE}\n{OPTIONS}']
    for q, s in VECTORS:
        if s != 36:
            key = f'{q}B{s}'
            body.append(f"""theorem demand{key} : goals{key} = demands {q} (OrbitLimits.cap {q}) {s} :=
  four (by decide +kernel)""")
    body.append(f'end {SPACE}')
    module(dest, 'RoundGoals', imports, body)


def projections(dest):
    imports = ['RoundUpper', 'RoundAlloc', 'RoundGoals', 'FourScope']
    imports += [f'RoundCheck{q}B{s}' for q, s in VECTORS if s != 36]
    body = [f'namespace {FOLD}\nopen Coins.Rounded\n{OPTIONS}\nnoncomputable section']
    for q in TIERS:
        body.append(f"""def rounded{q} : Coins.Integers.Archive :=
  ⟨fee40, fee36, fee{q}B32, fee{q}B28, fun i => xs{q}B32.getD i 0, fun i => xs{q}B28.getD i 0⟩

theorem good{q} : Coins.Integers.Good {q} (OrbitLimits.cap {q}) rounded{q} :=
  Coins.Rounded.good upper40 upper36 (by decide) demand{q}B32 demand{q}B28
    stage{q}B32 stage{q}B28 end{q}B32 end{q}B28""")
        for s, case in [(28, 'early'), (32, 'middle')]:
            body.append(f"""theorem projected{q}B{s} {{n : ℕ}} (h : n ≤ {q}) :
    Plan.Projected n {s} (fun i => xs{q}B{s}.getD i 0) :=
  Plan.Projected.{case} rounded{q} h (OrbitLimits.forecast {q} (by decide) (by decide)).valid good{q}""")
    body.append("""theorem projected77B36 {n : ℕ} (h : n ≤ 77) :
    Plan.Projected n 36 (fun i => xs77B36.getD i 0) :=
  Plan.Projected.late fee40 fee36 h upper40 upper36
    (fun i e => end77B36 i (Nat.le_trans e h))""")
    body.extend(f'#print axioms projected{q}B{s}' for q, s in VECTORS)
    body.append(f'end\nend {FOLD}')
    module(dest, 'GapProjections', imports, body)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    args.dest.mkdir(exist_ok=True, parents=True)
    allocations(args.dest)
    goals(args.dest)
    projections(args.dest)
