"""Reproduce the small shared D1 sources using the public catalog generator."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'tools'))
import d1_tariffs


def edge_values():
    B, D = 1 << 170, 2048**2*13**36
    v = [0]*1024+[B]

    def coeff(d):
        return 12**d*13**(36-d) if d <= 31 else 0

    for b in reversed(range(1024)):
        total = B*coeff(1024-b)*2048**2
        for i in range(4, 10):
            a = 1 << (9-i)
            for x in range((b+a)//(2*a), min(2**i, (b+31+a)//(2*a))+1):
                skip = max(0, (2*x-1)*a-b)
                nxt = min(1024, (2*x+1)*a)
                assert nxt > b
                total += 20500*coeff(skip)*v[nxt]
        v[b] = (total+D-1)//D
    assert v[0] == 1001573581218878 and max(v) < (1 << 171)
    return v


def edge_module():
    v = edge_values()
    rows, checks = [], []
    for k in range(32):
        block = sum(v[32*k+i] << (171*i) for i in range(32))
        rows.append(f"  | {k} => {block}")
        checks.append(f"theorem chunk{k} : ∀ b : Fin 32, checkRow ({32*k}+b.val) := by decide +kernel")
    return "\n".join(["""import Uniform2754OutsideTripleEdgePhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Repair
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
noncomputable section
def block : ℕ → ℕ""", *rows, """  | _ => 0

def base : ℕ := 2^170
def value (b : ℕ) := if b=1024 then base else ((block (b/32)) >>> (171*(b%32))) % 2^171

def coeff (d : ℕ) := if d ≤ 31 then 12^d*13^(36-d) else 0
def idx (b i : ℕ) := (b + 2^(9-i))/(2*2^(9-i))
def menu (b : ℕ) : List Token := (List.range' 4 6).flatMap fun i =>
  (List.range' (idx b i) (min (2^i) (idx (b+31) i)+1-idx b i)).map fun x => (i,x)
def due (b : ℕ) (e : Token) := coeff (skip b e) * value (nextPos e)
def checkRow (b : ℕ) := base * coeff (1024-b) * 2048^2 + 20500 * ((menu b).map (due b)).sum
  ≤ 13^36 * 2048^2 * value b
instance (b : ℕ) : Decidable (checkRow b) := by unfold checkRow; infer_instance""", *checks,
                      "end", "end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge", ""])


def compare(name, body):
    if (ROOT/'src'/f'{name}.lean').read_bytes() != body.encode():
        raise ValueError(f'{name} differs')
    print(name, 'matches', len(body.encode()), 'bytes')


if __name__ == '__main__':
    compare('Uniform2754IncompleteD1Catalog', d1_tariffs.statement()+'\n')
    compare('Uniform2754OutsideTripleEdgeTable', edge_module())
