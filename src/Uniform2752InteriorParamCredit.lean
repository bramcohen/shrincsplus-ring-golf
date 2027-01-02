import Uniform2752InteriorHistoryMatch

/-! One prefix record pays at most one candidate label. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι Λ : Type} [Fintype Λ]

def credit (last : Λ → Option ι) (R : Finset ι) (a : ι → ℚ) (l : Λ) : ℚ :=
  ∑ x ∈ R, if last l = some x then a x else 0

theorem credit_nn (last : Λ → Option ι) {R : Finset ι} {a : ι → ℚ}
    (pos : ∀ x ∈ R, 0 ≤ a x) (l : Λ) : 0 ≤ credit last R a l := by
  refine sum_nonneg fun x hx => ?_
  split
  · exact pos x hx
  · exact le_rfl

theorem credit_ge (last : Λ → Option ι) {R : Finset ι} {a : ι → ℚ}
    (pos : ∀ x ∈ R, 0 ≤ a x) {l : Λ} {x : ι} (mem : x ∈ R)
    (eq : last l = some x) : a x ≤ credit last R a l := by
  have bound := single_le_sum (s := R) (f := fun t => if last l = some t then a t else 0)
    (fun t ht => by split; exact pos t ht; exact le_rfl) mem
  rwa [if_pos eq] at bound

theorem credit_sum (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ)
    {R : Finset ι} {a : ι → ℚ} (pos : ∀ x ∈ R, 0 ≤ a x) :
    ∑ l, credit (latest S rank y f) R a l ≤ ∑ x ∈ R, a x := by
  unfold credit
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  by_cases e : ∃ l, latest S rank y f l = some x
  · obtain ⟨l,h⟩ := e
    rw [sum_eq_single_of_mem l (mem_univ _) (fun m _ ne =>
      if_neg (fun eq => ne (latest_unique eq h))), if_pos h]
  · have no : ∀ l, latest S rank y f l ≠ some x := fun l h => e ⟨l,h⟩
    simpa [no] using pos x hx

def envelope (last : Λ → Option ι) (R : Finset ι) (a : ι → ℚ)
    (E : Finset Λ) (L : ℚ) (l : Λ) :=
  ((if l ∈ E then 0 else L / Fintype.card Λ) + credit last R a l) / 2048

theorem envelope_step (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ)
    {R : Finset ι} {a : ι → ℚ} (pos : ∀ x ∈ R, 0 ≤ a x)
    {E : Finset Λ} {d : ℕ} {L A : ℚ} (num : d ≤ E.card)
    (live : (Fintype.card Λ : ℚ) ≤ L) (cap : ∑ x ∈ R, a x ≤ A) :
    let w := envelope (latest S rank y f) R a E L
    (∀ l, 0 ≤ w l) ∧ StepBound w ((max (L - d) 0 + A) / 2048) := by
  let base := fun l : Λ => if l ∈ E then (0:ℚ) else L / Fintype.card Λ
  have nn : 0 ≤ L / Fintype.card Λ := div_nonneg ((Nat.cast_nonneg _).trans live)
    (Nat.cast_nonneg _)
  have bp (l) : 0 ≤ base l := by unfold base; split <;> first | exact nn | exact le_rfl
  refine ⟨fun l => div_nonneg (add_nonneg (bp l) (credit_nn _ pos l)) (by norm_num),
    Or.inr (Or.inr ⟨2048,L,A,d,E,base,credit (latest S rank y f) R a,by norm_num,
      live,num,bp,?_,?_,(credit_sum S rank y f pos).trans cap,fun _ => le_rfl,le_rfl⟩)⟩
  · intro l
    unfold base
    split
    · exact nn
    · exact le_rfl
  · exact fun l h => if_pos h

#print axioms credit_nn
#print axioms credit_ge
#print axioms credit_sum
#print axioms envelope_step
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay
