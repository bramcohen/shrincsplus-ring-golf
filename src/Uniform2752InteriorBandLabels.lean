import Uniform2752InteriorFoldLabels

/-! A finite assignment order. At a live prefix either a head has a
prescribed label, or unavailable labels reduce the nonhead charge.
Only prefixes shorter than the given order need a certificate. -/

namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Λ : Type} [Fintype Λ]

/-- In the physical matching sum, the basic numerator loses d
labels before dividing by B. Any run-exit weights are added separately. -/
def Scaled (f : Λ → ℚ) (c : ℚ) : Prop :=
  ∃ (B L A : ℚ) (d : ℕ) (E : Finset Λ) (base extra : Λ → ℚ),
    0 < B ∧ (Fintype.card Λ : ℚ) ≤ L ∧ d ≤ E.card ∧
    (∀ x, 0 ≤ base x) ∧ (∀ x, base x ≤ L / Fintype.card Λ) ∧
    (∀ x ∈ E, base x = 0) ∧ (∑ x, extra x) ≤ A ∧
    (∀ x, f x ≤ (base x + extra x) / B) ∧ (max (L - d) 0 + A) / B ≤ c

theorem Scaled.sum {f : Λ → ℚ} {c : ℚ} (h : Scaled f c)
    (q0 : 0 < Fintype.card Λ) : ∑ x, f x ≤ c := by
  obtain ⟨B,L,A,d,E,base,extra,b0,hL,hE,pos,cap,zero,allow,each,price⟩ := h
  calc
    ∑ x, f x ≤ ∑ x, (base x + extra x) / B := sum_le_sum fun x _ => each x
    _ = ((∑ x, base x) + ∑ x, extra x) / B := by rw [← sum_div, sum_add_distrib]
    _ ≤ (max (L - d) 0 + A) / B := div_le_div_of_nonneg_right
      (add_le_add (nonhead_bound base E q0 hL hE pos cap zero) allow) b0.le
    _ ≤ c := price

def StepBound (f : Λ → ℚ) (c : ℚ) : Prop :=
  (∃ x, f x ≤ c ∧ ∀ y, y ≠ x → f y = 0) ∨
  (∃ (L : ℚ) (d : ℕ) (E : Finset Λ), (Fintype.card Λ : ℚ) ≤ L ∧ d ≤ E.card ∧
    (∀ x, f x ≤ L / Fintype.card Λ) ∧ (∀ x ∈ E, f x = 0) ∧ max (L - d) 0 ≤ c) ∨
  Scaled f c

theorem StepBound.sum {f : Λ → ℚ} {c : ℚ} (h : StepBound f c)
    (q0 : 0 < Fintype.card Λ) (f0 : ∀ x, 0 ≤ f x) : ∑ x, f x ≤ c := by
  rcases h with ⟨x,le,only⟩ | ⟨L,d,E,hL,hE,fL,fE,le⟩ | scaled
  · rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ ne => only y ne)]
    exact le
  · exact (nonhead_bound f E q0 hL hE f0 fL fE).trans le
  · exact scaled.sum q0

#print axioms Scaled.sum

structure Order (Λ : Type) where
  length : ℕ
  w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ
  c : ℕ → ℚ

namespace Order

def Valid (s : Order Λ) : Prop :=
  (∀ k < s.length, ∀ p x, 0 ≤ s.w k p x) ∧
  (∀ k < s.length, 0 ≤ s.c k) ∧
  ∀ k < s.length, ∀ p, chain s.w k p ≠ 0 → StepBound (s.w k p) (s.c k)

def amount (s : Order Λ) := total s.w s.length

def price (s : Order Λ) := ∏ k ∈ range s.length, s.c k

theorem bound {s : Order Λ} (valid : s.Valid) (q0 : 0 < Fintype.card Λ) :
    s.amount ≤ s.price := by
  let w : (k : ℕ) → (Fin k → Λ) → Λ → ℚ :=
    fun k p x => if k < s.length then s.w k p x else 0
  let c := fun k => if k < s.length then s.c k else 0
  have agree : ∀ n ≤ s.length, ∀ p, chain w n p = chain s.w n p := by
    intro n hn p
    exact prod_congr rfl fun i _ => if_pos (i.isLt.trans_le hn)
  have w0 : ∀ k p x, 0 ≤ w k p x := by
    intro k p x
    by_cases hk : k < s.length
    · simpa only [w, if_pos hk] using valid.1 k hk p x
    · simp [w,hk]
  have c0 : ∀ k, 0 ≤ c k := by
    intro k
    by_cases hk : k < s.length
    · simpa only [c, if_pos hk] using valid.2.1 k hk
    · simp [c,hk]
  have step : ∀ k p, chain w k p ≠ 0 → ∑ x, w k p x ≤ c k := by
    intro k p nz
    by_cases hk : k < s.length
    · rw [agree k hk.le p] at nz
      simpa only [w,c,if_pos hk] using (valid.2.2 k hk p nz).sum q0 (valid.1 k hk p)
    · simp [w,c,hk]
  calc s.amount = total w s.length := sum_congr rfl fun p _ => (agree _ le_rfl p).symm
    _ ≤ ∏ k ∈ range s.length, c k := chain_bound w c w0 c0 step _
    _ = s.price := prod_congr rfl fun _ hk => if_pos (mem_range.mp hk)

#print axioms bound
end Order
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
