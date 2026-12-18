import Uniform2754OrdinaryHistoryAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {A I M : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype M]

def massAt (w : I → A → ℚ) (f : A → M) (i : I) (m : M) : ℚ :=
  avg fun x => if f x=m then w i x else 0

theorem disintegrate (w : I → A → ℚ) (f : A → M) (P : (I → M) → ℚ) :
    avg (fun a : I → A => (∏ i,w i (a i))*P (f ∘ a)) =
    ∑ b : I → M,(∏ i,massAt w f i (b i))*P b := by
  have row (b : I → M) : (∏ i,massAt w f i (b i)) =
      (∑ a : I → A, ∏ i, if f (a i)=b i then w i (a i) else 0) / (Fintype.card (I → A):ℚ) := by
    unfold massAt avg
    rw [prod_div_distrib,prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum (fun i x => if f x=b i then w i x else 0)]
  simp_rw [row,div_mul_eq_mul_div]
  rw [←sum_div,avg]
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ (α:=I → M))]
  refine congrArg (fun z : ℚ => z / Fintype.card (I → A)) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (f ∘ a)]
  · simp
  · intro b _ ne
    obtain ⟨i,hi⟩ : ∃ i,f (a i)≠b i := by
      by_contra! h
      exact ne (funext h).symm
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_mul]
  · simp

#print axioms disintegrate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
