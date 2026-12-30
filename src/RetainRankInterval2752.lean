import RetainRankPrune2752

namespace RetainRankAxes2752
open Alias29.FastRows Alias29.PairLite
set_option autoImplicit false
set_option maxHeartbeats 700000

def low (c x : Nat) := if x ≤ c then x else 0
def high (c x : Nat) := min c x

def bounds (c x y z : Nat) :=
  (low c x + low c y + low c z, high c x + high c y + high c z)

def SumLaw (b S : Nat) :=
  ∀ x y z w, x < 10 → y < 10 → z < 10 → w < 10 →
    Alias29.FastEnd.fastMass b x y z w ≠ 0 →
    let p := bounds (cap b) x y z
    p.1 + low (cap b) w ≤ S ∧ S ≤ p.2 + high (cap b) w

private theorem clipTotal (f : Nat → Int) (n a b : Nat) (hb : b ≤ n)
    (h : ∀ i, i < n → (i < a ∨ b ≤ i) → f i = 0) :
    total (fun j => f (a+j)) (b-a) = total f n := by
  have upper : total f n = total f b := by
    have hz := empty (fun i => f (b+i)) (n-b) (fun i hi => h _ (by omega) (by omega))
    have ht := splitAt f b (n-b)
    rw [Nat.add_sub_of_le hb, hz, Int.add_zero] at ht
    exact ht
  rw [upper]
  by_cases ha : a ≤ b
  · have ht := splitAt f a (b-a)
    have hz := empty f a (fun i hi => h _ (by omega) (by omega))
    rw [Nat.add_sub_of_le ha, hz, Int.zero_add] at ht
    exact ht.symm
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), total]
  exact (empty f b (fun i hi => h _ (by omega) (by omega))).symm

def intervalLast (b S x y z : Nat) (d lead : Bool) (f : Nat → Int) :=
  if x < 10 ∧ y < 10 ∧ z < 10 then
    let p := bounds (cap b) x y z
    if p.1 ≤ S ∧ S ≤ p.2 + cap b then
      let a := S-p.2
      let upper := min (cap b+1) (S+1-p.1)
      let row := if lead then 0 else total (fun j => f (a+j)) (upper-a)
      if d then row else f (cap b+1) - row
    else 0
  else lastAxis b d lead f

theorem intervalLast_eq (b S x y z : Nat) (d lead : Bool) (f : Nat → Int)
    (law : SumLaw b S) (support : ∀ w, f w ≠ 0 → Alias29.FastEnd.fastMass b x y z w ≠ 0) :
    intervalLast b S x y z d lead f = lastAxis b d lead f := by
  unfold intervalLast
  split
  next h =>
    let p := bounds (cap b) x y z
    have hc := limit b
    have vis (i : Nat) (hi : i < cap b+1) (hn : f i ≠ 0) :
        p.1 + i ≤ S ∧ S ≤ p.2 + i := by
      have e := law x y z i h.1 h.2.1 h.2.2 (by omega) (support _ hn)
      simpa only [low, high, if_pos (by omega : i ≤ cap b), Nat.min_eq_right (by omega : i ≤ cap b)] using e
    dsimp only
    split
    · have e := clipTotal f (cap b+1) (S-p.2) (min (cap b+1) (S+1-p.1))
        (by omega) (by
          intro i hi bad
          by_cases hn : f i = 0
          · exact hn
          have := vis i hi hn
          omega)
      cases lead <;> cases d <;> simp [lastAxis, splitAxis, p] at e ⊢ <;> exact e
    · rename_i bad
      have lowZero : total f (cap b+1) = 0 := by
        apply empty
        intro i hi
        by_cases hn : f i = 0
        · exact hn
        have := vis i hi hn
        unfold p at *
        omega
      have top : f (cap b+1) = 0 := by
        by_cases hn : f (cap b+1) = 0
        · exact hn
        have := law x y z (cap b+1) h.1 h.2.1 h.2.2 (by omega) (support _ hn)
        simp [low, high] at this
        omega
      cases lead <;> cases d <;> simp [lastAxis, splitAxis, lowZero, top]
  next => rfl

def intervalRank (S u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :=
  run b (d 0) (decide (0 < k)) fun a x => run b (d 1) a fun c y =>
    run b (d 2) c fun e z => intervalLast b S x y z (d 3) e (charge u b k n v R m x y z)

theorem intervalRank_eq (S u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat)
    (m d : Mask) (law : SumLaw b S) :
    intervalRank S u b k n v R m d = shortRank u b k n v R m d := by
  have e (x y z : Nat) (lead : Bool) :
      intervalLast b S x y z (d 3) lead (charge u b k n v R m x y z) =
        lastAxis b (d 3) lead (charge u b k n v R m x y z) := by
    apply intervalLast_eq _ _ _ _ _ _ _ _ law
    intro w hn h
    exact hn (by simp [charge, h])
  simp only [intervalRank, shortRank, e]

end RetainRankAxes2752
