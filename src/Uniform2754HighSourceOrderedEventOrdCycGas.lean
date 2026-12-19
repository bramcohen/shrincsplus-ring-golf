import Uniform2754HighSourceOrderedEventOrdRunSum
/-!
The cyclic run gas cut at a zero activity (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.
Imports `OrdRunSum` (and through it `OrdPathGas`); second piece of A4.

Positions `0 .. m` lie on a cycle of length `m + 1`; a configuration `U` is a chosen set.  `getB U k` is `U k` for `k < m + 1`
and `false` outside, so that neighbours need no dependent indices.
* `cycOK U` : every chosen position has a chosen cyclic neighbour (the successor, the predecessor, with `m` and `0` adjacent).
* `adjC U` : the number of chosen positions whose cyclic successor is chosen.
* `Zcyc B m a` : the sum over the cyclic run configurations of `∏ a * B ^ adjC`.
* `Zcyc_cut` : if `a 0 = 0` (the cut), `Zcyc B m a = Zrun B m (Fin.tail a)`.
* `Zcyc_le_pow` : hence `Zcyc <= (1 + ρ) ^ pairPos m (Fin.tail a)` under the hypotheses of `Zrun_le_pow`.
A zero activity at another position `z` is rotated to `0` by the caller (the sum is invariant under rotating positions).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Gas
open Finset
open scoped Classical
noncomputable section

/-- `U k` for `k` in range, `false` outside. -/
def getB {n : ℕ} (V : Fin n → Bool) (k : ℕ) : Bool := if h : k < n then V ⟨k, h⟩ else false

theorem getB_cons_succ (n : ℕ) (b : Bool) (V : Fin n → Bool) (k : ℕ) :
    getB (Fin.cons b V : Fin (n + 1) → Bool) (k + 1) = getB V k := by
  unfold getB
  by_cases h : k < n
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ _ _ ⟨k, h⟩
  · rw [dif_neg (by omega), dif_neg h]

theorem getB_cons_zero (n : ℕ) (b : Bool) (V : Fin n → Bool) :
    getB (Fin.cons b V : Fin (n + 1) → Bool) 0 = b := by
  unfold getB
  rw [dif_pos (by omega)]
  exact Fin.cons_zero _ _

theorem getB_cons_one (n : ℕ) (b : Bool) (V : Fin n → Bool) :
    getB (Fin.cons b V : Fin (n + 1) → Bool) 1 = getB V 0 :=
  getB_cons_succ n b V 0

theorem getB_cons_iff (n : ℕ) (b : Bool) (V : Fin n → Bool) (k : ℕ) :
    getB (Fin.cons b V : Fin (n + 1) → Bool) k = true ↔
      (k = 0 ∧ b = true) ∨ (1 ≤ k ∧ getB V (k - 1) = true) := by
  cases k with
  | zero => simp [getB_cons_zero]
  | succ k => simp [getB_cons_succ]

theorem hd_eq_getB (n : ℕ) (V : Fin n → Bool) : hd n V = getB V 0 := by
  cases n with
  | zero => simp [hd, getB]
  | succ n => simp [hd, getB]

/-- The neighbour conditions of a line configuration with a boundary state. -/
def Lcond (n : ℕ) (U : Fin n → Bool) (c : Bool) : Prop :=
  ∀ j : Fin n, U j = true →
    (c = true ∧ j.val = 0) ∨ (1 ≤ j.val ∧ getB U (j.val - 1) = true) ∨ getB U (j.val + 1) = true

theorem Lcond_cons_false (n : ℕ) (V : Fin n → Bool) (c : Bool) :
    Lcond (n + 1) (Fin.cons false V) c ↔ Lcond n V false := by
  unfold Lcond
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · rintro ⟨-, h⟩ k hk
    have := h k hk
    simp [getB_cons_iff, getB_cons_succ] at this
    simp
    exact this
  · intro h
    refine ⟨by simp, fun k hk => ?_⟩
    have := h k hk
    simp [getB_cons_iff, getB_cons_succ]
    simpa using this

theorem Lcond_cons_true (n : ℕ) (V : Fin n → Bool) (c : Bool) :
    Lcond (n + 1) (Fin.cons true V) c ↔ (c = true ∨ getB V 0 = true) ∧ Lcond n V true := by
  unfold Lcond
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := h0 trivial
      simpa [getB_cons_one] using this
    · have := h k hk
      simp [getB_cons_iff, getB_cons_succ] at this ⊢
      tauto
  · rintro ⟨h0, h⟩
    refine ⟨fun _ => ?_, fun k hk => ?_⟩
    · simpa [getB_cons_one] using h0
    · have := h k hk
      simp [getB_cons_iff, getB_cons_succ]
      simpa [or_assoc] using this

theorem okR_iff : ∀ (n : ℕ) (U : Fin n → Bool) (c sat : Bool),
    okR n U c sat ↔ ((c = true → sat = true ∨ getB U 0 = true) ∧ Lcond n U c) := by
  intro n
  induction n with
  | zero =>
    intro U c sat
    constructor
    · intro h
      exact ⟨fun hc => Or.inl (h hc), fun j => j.elim0⟩
    · rintro ⟨h, -⟩ hc
      rcases h hc with h1 | h1
      · exact h1
      · simp [getB] at h1
  | succ n ih =>
    intro U c sat
    obtain ⟨b, V, rfl⟩ : ∃ (b : Bool) (V : Fin n → Bool), U = Fin.cons b V :=
      ⟨U 0, Fin.tail U, (Fin.cons_self_tail U).symm⟩
    cases b
    · rw [okR_cons_false, ih V false false, Lcond_cons_false]
      simp [getB_cons_zero]
      tauto
    · rw [okR_cons_true, ih V true (c || hd n V), Lcond_cons_true, hd_eq_getB]
      simp [getB_cons_zero]

/-- The number of adjacent chosen pairs, in closed form. -/
theorem adj_eq_sum : ∀ (n : ℕ) (V : Fin n → Bool),
    adj n V = ∑ k : Fin n, if V k = true ∧ getB V (k.val + 1) = true then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro V
    simp [adj]
  | succ n ih =>
    intro U
    obtain ⟨b, V, rfl⟩ : ∃ (b : Bool) (V : Fin n → Bool), U = Fin.cons b V :=
      ⟨U 0, Fin.tail U, (Fin.cons_self_tail U).symm⟩
    rw [adj_cons, Fin.sum_univ_succ, ih V]
    simp [getB_cons_one, getB_cons_succ, hd_eq_getB]

/-! ### The cyclic gas -/

/-- Every chosen position of the cycle `0 .. m` has a chosen cyclic neighbour. -/
def cycOK {m : ℕ} (U : Fin (m + 1) → Bool) : Prop :=
  ∀ i : Fin (m + 1), U i = true →
    getB U (i.val + 1) = true ∨ (i.val = m ∧ getB U 0 = true) ∨
      (1 ≤ i.val ∧ getB U (i.val - 1) = true) ∨ (i.val = 0 ∧ getB U m = true)

/-- The number of chosen positions whose cyclic successor is chosen. -/
def adjC {m : ℕ} (U : Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin (m + 1), if U i = true ∧ (getB U (i.val + 1) = true ∨ (i.val = m ∧ getB U 0 = true)) then 1 else 0

/-- The cyclic run gas: configurations on the cycle with every chosen position having a chosen neighbour. -/
def Zcyc (B : ℚ) (m : ℕ) (a : Fin (m + 1) → ℚ) : ℚ :=
  ∑ U : Fin (m + 1) → Bool, if cycOK U then wt (m + 1) a U * B ^ adjC U else 0

theorem cycOK_cons_false (m : ℕ) (V : Fin m → Bool) :
    cycOK (Fin.cons false V : Fin (m + 1) → Bool) ↔ Lcond m V false := by
  unfold cycOK Lcond
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · rintro ⟨-, h⟩ k hk
    have := h k hk
    simp [getB_cons_iff, getB_cons_succ, getB_cons_zero] at this
    simp
    tauto
  · intro h
    refine ⟨by simp, fun k hk => ?_⟩
    have := h k hk
    simp [getB_cons_iff, getB_cons_succ, getB_cons_zero]
    simp at this
    tauto

theorem adjC_cons_false (m : ℕ) (V : Fin m → Bool) :
    adjC (Fin.cons false V : Fin (m + 1) → Bool) = adj m V := by
  unfold adjC
  rw [Fin.sum_univ_succ, adj_eq_sum]
  simp [getB_cons_succ, getB_cons_zero]

/-- Cutting the cycle at a zero activity: the cyclic run gas is the line run gas on the other positions. -/
theorem Zcyc_cut (B : ℚ) (m : ℕ) (a : Fin (m + 1) → ℚ) (ha0 : a 0 = 0) :
    Zcyc B m a = Zrun B m (Fin.tail a) := by
  unfold Zcyc
  rw [sum_cons_bool, Zrun_eq_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hwt : wt (m + 1) a (Fin.cons true V) = 0 := by
    rw [wt_cons, ha0]
    simp
  have hwf : wt (m + 1) a (Fin.cons false V) = wt m (Fin.tail a) V := by
    rw [wt_cons]
    simp
  have hc : cycOK (Fin.cons false V : Fin (m + 1) → Bool) ↔ okR m V false false := by
    rw [cycOK_cons_false, okR_iff]
    simp
  have hadj := adjC_cons_false m V
  by_cases h : okR m V false false
  · have h' : cycOK (Fin.cons false V : Fin (m + 1) → Bool) := hc.2 h
    simp [hwt, hwf, hadj, h, h']
  · have h' : ¬ cycOK (Fin.cons false V : Fin (m + 1) → Bool) := fun h2 => h (hc.1 h2)
    simp [hwt, hwf, hadj, h, h']

theorem Zcyc_le_pow {B ρ α : ℚ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ)
    (a : Fin (m + 1) → ℚ) (ha0 : a 0 = 0) (ha : ∀ i, 0 ≤ a i) (hα : ∀ i, a i ≤ α)
    (hc : ∀ i, a i * B * α + a i * B * ρ ≤ ρ * (1 + ρ)) :
    Zcyc B m a ≤ (1 + ρ) ^ pairPos m (Fin.tail a) := by
  rw [Zcyc_cut B m a ha0]
  exact Zrun_le_pow hB hρ hα0 hα1 m (Fin.tail a) (fun i => ha i.succ) (fun i => hα i.succ)
    (fun i => hc i.succ)

#print axioms okR_iff
#print axioms adj_eq_sum
#print axioms Zcyc_cut
#print axioms Zcyc_le_pow
end
end Gas
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
