import Uniform2754CompleteBatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

variable {U : Fin n → Finset Ticket} {i : Fin n}

def batchPrice (U : Fin n → Finset Ticket) (F : Bucket n × Ticket → ℚ) (v : Ticket) :=
  (∑ a ∈ Fintype.piFinset U, F (a,v)) / Fintype.card (Bucket n)

theorem restricted (U : Fin n → Finset Ticket) (P : Bucket n → Prop) :
    probability (fun a => a ∈ Fintype.piFinset U ∧ P a) =
      (∑ a ∈ Fintype.piFinset U, Masks.ind (P a)) / Fintype.card (Bucket n) := by
  have eq (a : Bucket n) : Masks.ind (a ∈ Fintype.piFinset U ∧ P a) =
      if a ∈ Fintype.piFinset U then Masks.ind (P a) else 0 := by
    by_cases h : a ∈ Fintype.piFinset U <;> simp [Masks.ind,h]
  unfold probability avg
  simp_rw [eq]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]

theorem chargeRun {u l : ℕ} (lo : j+1+l ≤ d) (hi : d < 46)
    (sel : U i = batchOf H) (stable : Exposed k d H) (x : Ticket) (out : Bool)
    (P : Bucket n → Prop) (F : Bucket n × Ticket → ℚ)
    (pay : ∀ a ∈ Fintype.piFinset U, Masks.ind (P a) ≤
      avg (fun v => F (insertPair i a (couple j d x out (a i, force j u l v))))) :
    probability (fun a => a ∈ Fintype.piFinset U ∧ P a) ≤
      avg (fun v => batchPrice U F (force j u l v)) := by
  rw [restricted]
  refine (div_le_div_of_nonneg_right (sum_le_sum pay) (Nat.cast_nonneg _)).trans_eq ?_
  unfold batchPrice avg
  rw [← sum_div,batchRun (u:=u) lo hi sel stable x out F,← sum_div,sum_comm,div_right_comm]

#print axioms chargeRun
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
