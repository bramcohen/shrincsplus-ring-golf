import Uniform2754OrdinaryHistoryProbeRatio
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B S T : Type} [Fintype A] [Fintype B] {n d : ℕ}
abbrev Trace (A B : Type) (d : ℕ) := (Fin d → A) × B
abbrev Data (A B : Type) (d n : ℕ) := Fin n → Trace A B d

def total (M : Machine A B S) (s : S) (f : Data A B d n → ℚ) :=
  ∑ x,f x * ∏ i,M.price s (List.ofFn (x i).1) (x i).2

variable {M : Machine A B S} {L : Machine A B T}
theorem Ratio.total (R : Ratio M L) {s : S} {t : T} (live : R.live d s t)
    (f : Data A B d n → ℚ) (h : ∀ x,0 ≤ f x) :
    Compare.total M s f ≤ R.bound d s t ^ n * Compare.total L t f := by
  unfold Compare.total
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (h x)
  have u (i : Fin n) : M.price s (List.ofFn (x i).1) (x i).2 ≤
      R.bound d s t * L.price t (List.ofFn (x i).1) (x i).2 := by
    simpa only [List.length_ofFn] using
      R.sound (List.ofFn (x i).1) (x i).2 s t (by simpa only [List.length_ofFn] using live)
  have z := Finset.prod_le_prod (s:=univ) (fun i _ => M.positive s (List.ofFn (x i).1) (x i).2)
    (fun i _ => u i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using z

theorem enclosure (R : Ratio M L) (U : Ratio L M) {s : S} {t : T}
    (live : R.live d s t) (other : U.live d t s)
    (f : Data A B d n → ℚ) (h : ∀ x,0 ≤ f x) :
    total M s f ≤ R.bound d s t ^ n * total L t f ∧
    R.bound d s t ^ n * total L t f ≤ (R.bound d s t * U.bound d t s) ^ n * total M s f := by
  refine ⟨R.total live f h,?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (U.total other f h) (pow_nonneg (R.pos _ _ _ live) n)

#print axioms enclosure
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
