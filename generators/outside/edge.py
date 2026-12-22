D=2**170
def coeff(d):
 return 12**d*13**(36-d) if 0<=d<=31 else 0
def menu(b):
 for i in range(4,10):
  h=2**(9-i)
  for x in range((b+h)//(2*h),(b+31+h)//(2*h)+1):
   if x<=2**i:yield max(0,(2*x-1)*h-b),min((2*x+1)*h,1024)
L=[0]*1025
for b in reversed(range(1025)):
 u=D*coeff(1024-b)*2048**2 + 20500*sum(coeff(d)*L[t] for d,t in menu(b))
 L[b]=(u+13**36*2048**2-1)//(13**36*2048**2)
assert max(L)<2**171
with open('Uniform2754OutsideTripleEdgeTable.lean','w') as f:
 print('''import Uniform2754OutsideTripleEdgePhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Repair
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
noncomputable section
def block : ℕ → ℕ''',file=f)
 for i in range(32):
  print('  |',i,'=>',sum(L[32*i+j]<<(171*j) for j in range(32)),file=f)
 print('''  | _ => 0

def base : ℕ := 2^170
def value (b : ℕ) := if b=1024 then base else ((block (b/32)) >>> (171*(b%32))) % 2^171

def coeff (d : ℕ) := if d ≤ 31 then 12^d*13^(36-d) else 0
def idx (b i : ℕ) := (b + 2^(9-i))/(2*2^(9-i))
def menu (b : ℕ) : List Token := (List.range' 4 6).flatMap fun i =>
  (List.range' (idx b i) (min (2^i) (idx (b+31) i)+1-idx b i)).map fun x => (i,x)
def due (b : ℕ) (e : Token) := coeff (skip b e) * value (nextPos e)
def checkRow (b : ℕ) := base * coeff (1024-b) * 2048^2 + 20500 * ((menu b).map (due b)).sum
  ≤ 13^36 * 2048^2 * value b
instance (b : ℕ) : Decidable (checkRow b) := by unfold checkRow; infer_instance''',file=f)
 for i in range(32):
  print(f'theorem chunk{i} : ∀ b : Fin 32, checkRow ({32*i}+b.val) := by decide +kernel',file=f)
 print('end\nend Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge',file=f)
