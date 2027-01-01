import HeavyNearCases2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

variable {I W : Type} [Fintype W]

def portion (B : Finset I) (P : I → ℚ) (C : I → Prop) :=
  ∑ i ∈ B.filter C, P i

def partAt (P : I → ℚ) (C : I → Prop) (i : I) := if C i then P i else 0

theorem collect (B : Finset I) (P : I → ℚ) (C : W → I → Prop) :
    (∑ w, portion B P (C w)) = ∑ i ∈ B, ∑ w, partAt P (C w) i := by
  simp only [portion,sum_filter,partAt]
  exact sum_comm

theorem pays (P : I → ℚ) (C : W → I → Prop) (i : I) (h : 0 ≤ P i) (w : W) :
    C w i → P i ≤ ∑ a, partAt P (C a) i := by
  intro hw
  have eq : P i = partAt P (C w) i := (if_pos hw).symm
  exact eq.trans_le (single_le_sum (f := fun a => partAt P (C a) i)
    (fun a _ => by unfold partAt; split <;> first | exact h | exact le_rfl) (mem_univ w))

theorem cover (B : Finset I) (P : I → ℚ) (pp : ∀ i ∈ B, 0 ≤ P i)
    (A : Option (Fin 6) → I → Prop) (U : Fin 11 → Fin 4 → FreeKey → I → Prop)
    (V : Fin 11 → Fin 4 → Fin 6 → I → Prop)
    (all : ∀ i ∈ B, (∃ m, A m i) ∨ (∃ z b w, U z b w i) ∨ (∃ z b m, V z b m i)) :
    (∑ i ∈ B, P i) ≤ (∑ m, portion B P (A m)) +
      ∑ z, ∑ b, ((∑ w, portion B P (U z b w)) + (∑ m, portion B P (V z b m))) := by
  let Q (i : I) (z : Fin 11) (b : Fin 4) :=
    (∑ w, partAt P (U z b w) i) + ∑ m, partAt P (V z b m) i
  have eq (z : Fin 11) (b : Fin 4) :
      (∑ w, portion B P (U z b w)) + (∑ m, portion B P (V z b m)) =
      ∑ i ∈ B, Q i z b := by rw [collect,collect,← sum_add_distrib]
  simp_rw [eq]
  rw [collect,show (∑ z, ∑ b, ∑ i ∈ B, Q i z b) = ∑ i ∈ B, ∑ z, ∑ b, Q i z b by
    simp_rw [show ∀ z, (∑ b, ∑ i ∈ B, Q i z b) = ∑ i ∈ B, ∑ b, Q i z b from fun z => sum_comm]
    exact sum_comm,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have nn (C : I → Prop) : 0 ≤ partAt P C i := by
    unfold partAt
    split
    · exact pp i hi
    exact le_rfl
  have qnn (z b) : 0 ≤ Q i z b :=
    add_nonneg (sum_nonneg fun _ _ => nn _) (sum_nonneg fun _ _ => nn _)
  have sub (z b) : Q i z b ≤ ∑ a, ∑ c, Q i a c :=
    (single_le_sum (f := Q i z) (fun _ _ => qnn _ _) (mem_univ b)).trans
      (single_le_sum (f := fun a => ∑ c, Q i a c)
        (fun _ _ => sum_nonneg fun _ _ => qnn _ _) (mem_univ z))
  rcases all i hi with ⟨m,h⟩|other
  · exact le_add_of_le_of_nonneg (pays P A i (pp i hi) m h)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => qnn _ _)
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => nn _) ?_
  rcases other with ⟨z,b,w,h⟩|⟨z,b,m,h⟩
  · exact le_trans (le_add_of_le_of_nonneg (pays P (U z b) i (pp i hi) w h)
      (sum_nonneg fun _ _ => nn _)) (sub z b)
  exact le_trans (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => nn _)
    (pays P (V z b) i (pp i hi) m h)) (sub z b)
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.collect
#print axioms MarkerTerms.NearArc.pays
#print axioms MarkerTerms.NearArc.cover
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
