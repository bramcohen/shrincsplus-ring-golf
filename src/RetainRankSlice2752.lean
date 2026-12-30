import RetainRankAxes2752

namespace RetainRankAxes2752
open Alias29.FastRows Alias29.PairLite
set_option autoImplicit false
set_option maxHeartbeats 500000

def splitAxis (b : Nat) (d lead : Bool) (f : Nat → Int) (high : Int) :=
  let low := total (fun i => f (lead.toNat+i)) (cap b+1-lead.toNat)
  if d then low else high - low

theorem empty (f : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    total f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih (fun i hi => h i (by omega)), h n (by omega), Int.add_zero]

theorem limit (b : Nat) : cap b ≤ 8 := by
  unfold cap
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem boundedAxis (b : Nat) (d lead : Bool) (f g : Nat → Int) (high : Int)
    (lo : lead = true → g 0 = 0)
    (hi : ∀ i, cap b+1 < i → i < 10 → g i = 0)
    (mid : ∀ i, lead.toNat ≤ i → i ≤ cap b → f i = g i)
    (top : high = g (cap b+1)) :
    splitAxis b d lead f high = axis b d g := by
  have hc := limit b
  have hs : lead.toNat ≤ 1 := by cases lead <;> decide
  have low : total (fun i => f (lead.toNat+i)) (cap b+1-lead.toNat) =
      total g (cap b+1) := by
    have hz : total g lead.toNat = 0 := by
      cases lead
      · rfl
      · exact empty g 1 (fun i h => by rw [show i=0 by omega]; exact lo rfl)
    have h := splitAt g lead.toNat (cap b+1-lead.toNat)
    rw [show lead.toNat+(cap b+1-lead.toNat) = cap b+1 by omega, hz, Int.zero_add] at h
    rw [h]
    apply onRange
    intro i h
    apply mid <;> omega
  have upper : total (fun i => g (cap b+1+i)) (10-(cap b+1)) = high := by
    have h := splitAt (fun i => g (cap b+1+i)) 1 (10-(cap b+1)-1)
    rw [show 1+(10-(cap b+1)-1) = 10-(cap b+1) by omega] at h
    rw [h, empty (fun i => g (cap b+1+(1+i))) _ (fun i h => hi _ (by omega) (by omega)),
      Int.add_zero, top]
    simp [total]
  rw [splitAxis, axis, Nat.min_eq_right (by omega : cap b+1 ≤ 10)]
  simp only [low, upper]

def run (b : Nat) (d lead : Bool) (f : Bool → Nat → Int) :=
  splitAxis b d lead (f lead) (f false (cap b+1))

def keep (b : Nat) (lead : Bool) (i : Nat) :=
  decide (lead.toNat ≤ i ∧ i ≤ cap b+1)

def nextBit (b : Nat) (lead : Bool) (i : Nat) := lead && decide (i ≤ cap b)

theorem run_eq (b : Nat) (d lead : Bool) (f : Bool → Nat → Int) :
    run b d lead f = axis b d (fun i =>
      if keep b lead i then f (nextBit b lead i) i else 0) := by
  apply boundedAxis
  · intro h
    simp [h, keep]
  · intro i hi _
    simp [keep, Nat.not_le_of_gt hi]
  · intro i hi h
    simp [keep, hi, show i ≤ cap b+1 by omega, nextBit, h]
  · have hl : lead.toNat ≤ cap b+1 := by cases lead <;> simp
    simp [keep, hl, nextBit, show ¬cap b+1 ≤ cap b by omega]

theorem through (p : Bool) (b : Nat) (d : Bool) (f : Nat → Int) :
    (if p then axis b d f else 0) = axis b d (fun i => if p then f i else 0) := by
  cases p
  · simp only [Bool.false_eq_true, if_false, axis_eq, Int.mul_zero]
    exact (empty _ _ (fun _ _ => rfl)).symm
  · rfl

theorem axis_congr (b : Nat) (d : Bool) (f g : Nat → Int)
    (h : ∀ i, i < 10 → f i = g i) : axis b d f = axis b d g := by
  rw [axis_eq, axis_eq]
  apply onRange
  intro i hi
  rw [h i hi]

def reduced (b : Nat) (lead : Bool) (f : Charge) (d : Mask) :=
  run b (d 0) lead fun a x => run b (d 1) a fun c y =>
    run b (d 2) c fun e z => run b (d 3) e fun g w =>
      if g then 0 else f x y z w

def survives (b : Nat) (lead : Bool) (x y z w : Nat) :=
  let a := nextBit b lead x
  let c := nextBit b a y
  let e := nextBit b c z
  keep b lead x && keep b a y && keep b c z && keep b e w && !nextBit b e w

theorem reduced_eq (b : Nat) (lead : Bool) (f : Charge) (d : Mask)
    (ok : ∀ x y z w, x < 10 → y < 10 → z < 10 → w < 10 →
      f x y z w ≠ 0 → survives b lead x y z w = true) :
    reduced b lead f d = contract b f d := by
  simp only [reduced, run_eq, through, contract]
  apply axis_congr; intro x hx
  apply axis_congr; intro y hy
  apply axis_congr; intro z hz
  apply axis_congr; intro w hw
  by_cases h : f x y z w = 0
  · simp [h]
  have hs := ok x y z w hx hy hz hw h
  simp only [survives, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hs
  simp at he
  simp [ha,hb,hc,hd,he]

end RetainRankAxes2752
