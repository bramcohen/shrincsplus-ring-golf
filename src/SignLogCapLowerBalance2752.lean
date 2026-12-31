import SignLogCapLowerCredit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def blocksLeft (l : Layer) (a : Account) := 2*slots l - 2*Account.total l a
def remaining (l : Layer) (a : Account) (q : Nat) := work l - (Account.cost l a + 200000 + q)

variable {l : Layer} {a b : Account} {i step r v q k d : Nat}

structure Pays (l : Layer) (a : Account) (q : Nat) (b : Account) (k c o : Nat) : Prop where
  blocks : c + blocksLeft l b ≤ blocksLeft l a
  cost : o + remaining l b k ≤ remaining l a q
  less : remaining l b k < remaining l a q

theorem budget_room (l : Layer) : 400000 ≤ 252*slots l := by cases l <;> decide

theorem ample (valid : Account.Valid l a) (le : q ≤ 130000) :
    1000 ≤ remaining l a q := by
  have := valid.budget.2
  have := budget_room l
  unfold remaining
  omega

theorem phases (valid : Account.Valid l a) (advance : q + d ≤ k)
    (limit : k ≤ 130000) (pos : 0 < d) : Pays l a q a k 0 d := by
  have := ample valid limit
  constructor
  · omega
  all_goals unfold remaining at *; omega

theorem Charge.pays (charge : Charge l a i step r v) (depth : d ≤ 1984) :
    Pays l a (64*d+16) (a.scan i v) (64*d+34) 0 (18+4*v) := by
  have room := ample charge.valid (q := 64*d+34) (by omega)
  have := charge.cost
  constructor
  · rw [blocksLeft,blocksLeft,charge.blocks,Nat.zero_add]
  all_goals unfold remaining at *; omega

theorem Produced.pays (prod : Produced l a b i v) (depth : d ≤ 1984) :
    Pays l a (64*(d+1)+16) b (64*d) 1 (77+4*v+returnCost i (a.len i)) := by
  have room := ample prod.valid (q := 64*d) (by omega)
  have := prod.cost
  have := prod.blocks
  have := prod.valid.budget.1
  constructor
  · unfold blocksLeft; omega
  all_goals unfold remaining at *; omega

theorem tip_pays (valid : Account.Valid l a) (lo : 4 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (depth : d ≤ 1984) :
    Pays l a (64*(d+1)+6) (a.bump i) (64*d) 2 (103+7*a.len i) := by
  have room := ample (valid.bump_one free) (q := 64*d) (by omega)
  have cost := Account.bump_cost a (by omega : 2 ≤ i) hi
  rw [Account.price,if_neg (by omega : ¬ i < 4)] at cost
  have := Account.bump_total a (by omega : 2 ≤ i) hi
  have := (valid.bump_one free).budget.1
  constructor
  · unfold blocksLeft; omega
  all_goals unfold remaining at *; omega

#print axioms phases
#print axioms Charge.pays
#print axioms Produced.pays
#print axioms tip_pays
end Alias29.U2752.LogHeap.Meter
