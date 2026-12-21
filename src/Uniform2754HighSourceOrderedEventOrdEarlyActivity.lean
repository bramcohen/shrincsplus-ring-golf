import Uniform2754HighSourceOrderedEventOrdEarlyContraction

/-! Eliminate all occurrences outside the requested labels. The
nonconstant part of a hidden visit has at least one active child.
At a pinned visit both children can be inactive. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {R : ℕ → Slice} {E : Field} {A : Finset Pin}

def mask (A : Finset Pin) : PinFlow Pin →+* PinFlow Pin where
  toFun f := ⟨fun U => if U ⊆ A then f.coeff U else 0⟩
  map_zero' := by ext; simp [zero_coeff]
  map_one' := by
    ext U
    by_cases h : U = ∅ <;> simp [one_coeff,h]
  map_add' := by
    intro f g
    ext U
    simp only [add_coeff]
    split <;> simp
  map_mul' := by
    intro f g
    ext U
    simp only [mul_coeff]
    by_cases h : U ⊆ A
    · rw [if_pos h]
      refine sum_congr rfl fun B hb => ?_
      rw [if_pos ((mem_powerset.mp hb).trans h), if_pos (sdiff_subset.trans h)]
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro B _
      by_cases hb : B ⊆ A
      · have hd : ¬ U \ B ⊆ A := by
          intro he
          apply h
          intro p hp
          by_cases hu : p ∈ B
          · exact hb hu
          exact he (mem_sdiff.mpr ⟨hp,hu⟩)
        rw [if_neg hd, mul_zero]
      rw [if_neg hb, zero_mul]

theorem mask_coeff (f : PinFlow Pin) (U : Finset Pin) :
    (mask A f).coeff U = if U ⊆ A then f.coeff U else 0 := rfl

theorem mask_active (f : PinFlow Pin) :
    mask A (activePart f) = activePart (mask A f) := by
  ext U
  simp only [mask_coeff, activePart]
  split_ifs <;> rfl

theorem mask_C (e : ℝ) : mask A (C e) = C e := by
  ext U
  by_cases h : U = ∅ <;> simp [mask_coeff,C_coeff,h]

theorem mask_X (p : Pin) : mask A (X p) = if p ∈ A then X p else 0 := by
  ext U
  by_cases h : U = {p} <;> by_cases hp : p ∈ A <;> simp [mask_coeff,h,hp,X,zero_coeff]

def live (R : ℕ → Slice) (E : Field) (A : Finset Pin) :
    ℕ → ℕ → Site → Site → PinFlow Pin
  | 0, _, _, _ => 0
  | m+1, t, x, c =>
    if c ∈ R (t+1) then 0 else
    let a := live R E A m (t+1) c (step c false)
    let b := live R E A m (t+1) c (step c true)
    C (E t c) *
      (if (t+1,c) ∈ A then
        if (gates R A).legal t x c then X (t+1,c) * ((1+a)*(1+b)) else 0
      else a+b+a*b)

theorem live_empty (m t : ℕ) (x c : Site) :
    (live R E A m t x c).coeff ∅ = 0 := by
  induction m generalizing t x c with
  | zero => rfl
  | succ m ih =>
    rw [live]
    split_ifs <;> simp [zero_coeff, C_mul_coeff, X_mul_coeff, add_coeff, mul_coeff_empty, ih]

theorem active_pair {a b : PinFlow Pin} (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) :
    activePart ((1+a)*(1+b)) = a+b+a*b := by
  rw [show (1+a)*(1+b) = 1+(a+b+a*b) by ring]
  ext U
  by_cases h : U = ∅
  · simp [h, activePart, add_coeff, mul_coeff_empty, ha, hb]
  · simp [h, activePart, add_coeff, one_coeff]

theorem mask_tree (m t : ℕ) (x c : Site) :
    mask A ((gates R A).tree R E X m t x c) = 1 + live R E A m t x c := by
  induction m generalizing t x c with
  | zero => simp [Gates.tree,live]
  | succ m ih =>
    rw [Gates.tree, live]
    unfold Gates.edge
    by_cases hp : (t+1,c) ∈ A <;> by_cases hl : (gates R A).legal t x c <;>
      by_cases hr : c ∈ R (t+1) <;>
      simp [hr, hp, hl, show (gates R A).hidden (t+1,c) ↔ (t+1,c) ∉ A from Iff.rfl,
        mask_C, mask_X, mask_active, ih, active_pair, live_empty]

theorem live_late (m t : ℕ) (x c : Site) (h : ∀ p ∈ A, p.1 ≤ t) :
    live R E A m t x c = 0 := by
  induction m generalizing t x c with
  | zero => rfl
  | succ m ih =>
    have hp : (t+1,c) ∉ A := fun he => Nat.not_succ_le_self t (h _ he)
    have hx : ∀ p ∈ A, p.1 ≤ t+1 := fun p he => Nat.le_succ_of_le (h p he)
    simp [live, hp, ih _ _ _ hx]

theorem live_cut (m t H : ℕ) (x c : Site) (h : ∀ p ∈ A, p.1 ≤ H) :
    live R E A m t x c = live R E A (min m (H-t)) t x c := by
  induction m generalizing t x c with
  | zero => simp
  | succ m ih =>
    by_cases ht : H ≤ t
    · rw [live_late _ _ _ _ (fun p hp => (h p hp).trans ht), Nat.sub_eq_zero_of_le ht]
      simp [live]
    have e : min (m+1) (H-t) = min m (H-(t+1)) + 1 := by omega
    rw [e,live,live,ih,ih]

theorem relaxed_live (N : ℕ) :
    relaxed R E N A =
      (∏ t ∈ range N, ∏ x ∈ R t, ∏ c ∈ kids {x},
        (1 + live R E A (N-(t+1)) t x c)).coeff A := by
  unfold relaxed
  conv =>
    lhs
    rw [← show ∀ f : PinFlow Pin, (mask A f).coeff A = f.coeff A from
      fun f => by simp [mask_coeff]]
  simp only [map_prod, mask_tree]

#print axioms relaxed_live
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
