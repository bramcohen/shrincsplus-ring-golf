from pathlib import Path
import sys
P=Path(sys.argv[1])
R=1<<160;T=R**7
values={}
for row in (P/'pairs.txt').read_text().splitlines():
 b,k,e,l,i,z,a,unit,*c=map(int,row.split())
 x=sum(16*v*R**h for h,v in enumerate(c))
 assert x<T and sum(c)*16<R
 key=(b,e,l,i,z,a)
 values[key]=values.get(key,0)+x*T**k
def params(b):return [(16,0),(16,1),(32,1),(64,1),(16,2),(16,9)][b]
def boolstr(i):return ['false','true'][i]
def source(b,e):
 u,s=params(b)
 r=['import Alias29ContactsPairGatherCell','namespace Alias29.PairLite',
    'set_option maxHeartbeats 150000000','set_option maxRecDepth 40000',
    'set_option exponentiation.threshold 400000']
 for l in range(7-e):
  stem=f'packet{b}{e}{l}'
  for i in range(2):
   for o in range(2):
    name=stem+f'_{i}{o}'
    t=' '.join(f'0x{values.get((b,e,l,i,o,a),0):x}' for a in range(3))
    r.extend([f'def {name} := trio {t}',
      f'theorem {name}_ok : agrees {u} {s} {e} {l} {boolstr(i)} {boolstr(o)} {name} := by decide +kernel'])
  r.extend([f'def {stem} (i o : Bool) := if i then (if o then {stem}_11 else {stem}_10) else (if o then {stem}_01 else {stem}_00)',
    f'theorem {stem}_ok (i o : Bool) : agrees {u} {s} {e} {l} i o ({stem} i o) := by',
    '  cases i <;> cases o',
    *[f'  · exact {stem}_{i}{o}_ok'for i in range(2)for o in range(2)]])
 r.extend([f'#print axioms packet{b}{e}{6-e}_ok','end Alias29.PairLite'])
 return '\n'.join(r)+'\n'
def main():
 result={}
 for b in (0,1,2,3,4,5):
  for e in reversed(range(7)):
   name=f'Alias29ContactsPairGatherPool{b}{e}'
   text=source(b,e)
   if (b,e) in [(4,2),(5,2)]:
    head=text[:text.index('def packet')]
    t=text.index(f'def packet{b}{e}2_00')
    parts={'Front':text[:t]+'end Alias29.PairLite\n',
      'Back':head+text[t:text.index('#print')]+'end Alias29.PairLite\n',
      '':f'import {name}Front\nimport {name}Back\n#print axioms Alias29.PairLite.packet{b}{e}4_ok\n'}
   else:parts={'':text}
   for suffix,s in parts.items():
    f=Path(name+suffix+'.lean')
    if f.name in wanted:
        f.write_text(s)
wanted=set(Path(sys.argv[2]).read_text().split()[1::2])
main()
quotes = (P/'quotes.txt').read_text().splitlines()
rows = ''.join(f'  | {i},{q} => {v}\n' for i,q,v in (row.split() for row in quotes))
Path('Alias29ContactsPairCapQuote.lean').write_text('''import Alias29ContactsPairPackedCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536
namespace Capped
def proposed (k q : ℕ) : ℕ :=
  match k,q with
'''+rows+'''  | _,_ => 0
def targetPrice : RawRates := fun k n => Load.unitCap k * (proposed k.val n / (2:ℚ)^192)
theorem lowBudget : smallBill targetPrice ≤ 2473 / 10^6 := by decide +kernel
theorem highBudget : largeBill (during (fun k n => targetPrice k (tierAt k n))) ≤ 78 / 10^6 := by decide +kernel
#print axioms lowBudget
#print axioms highBudget
def Checked (k : Fin 3) (q : ℕ) (seen : Bool) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) seen Q ≤ proposed k.val q / (2:ℚ)^192

theorem bound (k : Fin 3) (q : ℕ) (seen : Bool) (h : Checked k q seen) :
    occurrenceCost shallow k q + (if seen then occurrenceCost directHit k q else 0)
      ≤ targetPrice k q := by
  obtain ⟨Q,t,u⟩ := h
  exact (limit k q seen Q t).trans (mul_le_mul_of_nonneg_left u (Load.capPos _))

theorem lowCharge (h : ∀ k : Fin 3, ∀ i : Fin 28, Checked k (i.val+1) false) :
    smallBill pairedRate ≤ 2473/10^6 := by
  apply le_trans _ lowBudget
  apply tableMono
  intro k i
  change occurrenceCost shallow k (i.val+1) ≤ _
  simpa only [Bool.false_eq_true,if_false,add_zero] using bound k _ false (h k i)

theorem largeCharge (h : ∀ k q, 28 < q → q < edgeCut k → tierAt k q=q → Checked k q true) :
    largeBill (during bothRate) ≤ 78/10^6 := by
  apply le_trans _ highBudget
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,b,c⟩ := tiers k q l u
    exact (tier k q a).trans (bound k _ true (h k _ (l.trans_le a) b c))
  exact le_rfl
#print axioms lowCharge
#print axioms largeCharge
variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem check (k : Fin 3) (seen : Bool) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) seen).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q seen (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p

theorem finish (k : Fin 3) (seen : Bool)
    (h : Compact (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := check k seen (h.roll (widthOK k)) p
#print axioms finish
end Capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
''')
