"""Write the reusable low histogram and a proof per population. No external premises for the arithmetic."""
import uniform2754_small_exact as e
from packing import fold,hx,vector
from pathlib import Path
import sys
def write(name,lines):
 Path('Uniform2754Small'+name+'.lean').write_text('\n'.join(lines)+'\n')
def base():
 out=['import Uniform2754SmallBank','namespace Uniform2754.Small.Packed.Series',
 'set_option maxRecDepth 12000','def data : ℕ → ℕ → ℕ']
 for s in range(6):
    for k in range(9):
        vals=[fold([dict(e.masses(s,k,m)[0]).get(i,0) for i in range(k+m+1)],192) for m in range(9-k)]
        out.append(f' | {s}, {k} => '+hx(fold(vals,192*9)))
 out+=[' | _, _ => 0','def low : Low := fun s k => base (data s k)',
 'def lookup (a : ℕ → ℕ → ℕ) : Bank := fun u b => get (a (if 5 ≤ b then 16 else u) b)',
 'def checks (n : ℕ) (v : Bank) (u start len : ℕ) :=','  (List.range len).all fun b => test low n v u (b+start)',
 '''theorem split {z : ℕ → ℕ → ℕ} {n u b : ℕ}
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11)
    (l : checks n (lookup z) 16 0 5 = true)
    (m : checks n (lookup z) 32 0 5 = true)
    (r : checks n (lookup z) 64 0 5 = true)
    (t : checks n (lookup z) 16 5 6 = true) :
    test low n (lookup z) u b = true := by
  simp only [checks,List.all_eq_true,List.mem_range,Nat.add_zero] at l m r t
  by_cases h : b<5
  · rcases hu with h'|h'|h' <;> subst u
    · exact l b h
    · exact m b h
    · exact r b h
  have e := t (b-5) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  have h0 : b ≠ 0 := by omega
  have h1 : b ≠ 1 := by omega
  have h2 : ¬ b ≤ 2 := by omega
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have sk : skip u b = skip 16 b := by simp [skip,h0,h1]
  have sh : shape u b = shape 16 b := by simp only [shape,sk]
  have hst : hist low u b = hist low 16 b := by funext k m; simp only [hist,sk,sh]
  have dn : denominator u b = denominator 16 b := by funext k m; simp only [denominator,sh]
  simpa [test,num,den,lookup,h0,h1,h2,h3,h4,hst,dn,show 5 ≤ b by omega,show 5 ≤ b+1 by omega] using e
end Uniform2754.Small.Packed.Series''']
 write('Base',out)
def generate(q):
 out=['import Uniform2754SmallBase',f'namespace Uniform2754.Small.Packed.Series.Q{q}',
 'set_option maxHeartbeats 120000000','set_option maxRecDepth 30000','set_option exponentiation.threshold 60000',
 'def val : ℕ → ℕ → ℕ']
 for u in (16,32,64):
    D={(j,k):v for _,_,j,k,v,_ in e.solve(q,u)}
    with open("bank.txt","a") as bank:
        print(q,u,*(D[0,k] for k in range(q+1)),file=bank)
    for b in range(12 if u==16 else 5):
        out.append(f' | {u}, {b} => {vector(D,q,b)}')
 out+=[' | _, _ => 0','def v := lookup val']
 for i,(u,j,n) in enumerate([(16,0,5),(32,0,5),(64,0,5),(16,5,6)]):
    out.append(f'theorem pass{i} : checks {q} v {u} {j} {n} = true := by decide +kernel')
 out+=[f'theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :',
 f'    test low {q} v u b = true := Series.split (z:=val) hu hb pass0 pass1 pass2 pass3',
 '#print axioms verified',f'end Uniform2754.Small.Packed.Series.Q{q}']
 write('Q'+str(q),out)
if __name__=='__main__':
 e.init(sys.argv[1])
 Path("bank.txt").write_text("")
 base()
 for n in range(1,29):
    generate(n)
