import Alias29IntegerRound
import Alias29PlainTail
namespace Alias29.Integer
open Finset Radix
open Short2755.Primary.RootGame.Alias29.Reentry (dyad dyadCeil)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000
set_option exponentiation.threshold 70000
def Tallied (x : Triple) (n : ℕ) :=
  x.flat ≤ n ∧ x.zero ≤ n ∧ ∀ j < 65, unpack B x.many j ≤ n
def readRaw (x : Triple) (r : ℕ) :=
  if r=0 then x.zero else unpack B x.many (r-1)
def cost (x : Triple) (r : ℕ) := dyad x.flat + dyad (readRaw x r) / S
theorem tallyAdd {x y : Triple} {l n : ℕ} (a : Tallied x l) (b : Tallied y n) (h : l+n < B) :
    Tallied (plus x y) (l+n) ∧ ∀ r ≤ 65, cost (plus x y) r = cost x r + cost y r := by
  have e (j : ℕ) (hj : j < 65) :
      unpack B (plus x y).many j = unpack B x.many j + unpack B y.many j :=
    addAt _ _ _ _ fun i hi => (Nat.add_le_add (a.2.2 i (hi.trans_lt hj)) (b.2.2 i (hi.trans_lt hj))).trans_lt h
  refine ⟨⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2.1 b.2.1,?_⟩,?_⟩
  · intro j hj
    rw [e j hj]
    exact Nat.add_le_add (a.2.2 j hj) (b.2.2 j hj)
  intro r hr
  have t : readRaw (plus x y) r = readRaw x r + readRaw y r := by
    by_cases u : r=0
    · subst r;rfl
    simp only [readRaw,if_neg u,e (r-1) (by omega)]
  rw [cost,t,cost,cost]
  simp only [dyad,plus,Nat.cast_add]
  ring
theorem tallySum (f : ℕ → Triple) (n m : ℕ) (h : n*m < B)
    (a : ∀ i < n, Tallied (f i) m) :
    Tallied (total3 f n) (n*m) ∧
    ∀ r ≤ 65, cost (total3 f n) r = ∑ i ∈ range n, cost (f i) r := by
  induction n with
  | zero =>
    simp [Tallied,total3,cost,dyad,readRaw,Radix.field]
  | succ n ih =>
    rw [Nat.succ_mul] at h ⊢
    have t := ih (by omega) (fun i hi => a i (by omega))
    have e := tallyAdd t.1 (a n (by omega)) h
    rw [total3]
    refine ⟨e.1,fun r hr => ?_⟩
    rw [e.2 r hr,t.2 r hr,sum_range_succ]
theorem ceilLe (n y : ℕ) (hy : 0<y) : ceil n y ≤ n :=
  ceilCap _ _ _ hy (Nat.le_mul_of_pos_left n hy)
theorem tallyFinish {v : Triple} (a : Tallied v (2^478)) (r : ℕ) (hr : r≤65) :
    cost v r ≤ dyad (unpack B (finish v) r) := by
  have hp : 0 < S := by decide
  have e (x : ℕ) (hx : x ≤ 2^478) : ceil x S + v.flat < B :=
    (Nat.add_le_add ((ceilLe _ _ hp).trans hx) a.1).trans_lt (by decide +kernel)
  have t : unpack B (finish v) r = ceil (readRaw v r) S + v.flat := by
    cases r with
    | zero => exact readBase v (e _ a.2.1)
    | succ i =>
      refine readFinish v i (by omega) (e _ a.2.1) (fun j hj => ?_) (fun j hj => e _ (a.2.2 j (by omega)))
      exact (Nat.add_le_add (a.2.2 j (by omega)) (le_refl (S-1))).trans_lt (by decide +kernel)
  rw [t,cost,add_comm]
  refine le_trans (add_le_add (dyadCeil _ _ hp) le_rfl) (le_of_eq ?_)
  simp only [dyad,Nat.cast_add,add_div]
#print axioms tallyFinish
end
end Alias29.Integer
