import Uniform2754ChainLateProofLocalCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths PhysicalRanks

theorem meanFirst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    avg (fun ab : A × B => f ab.1) = avg f := by
  rw [avgProd]
  simp only [avgConst]

theorem coreMean (k : Fin 3) (f : Core k → (Fin n → Core k) → ℚ) :
    avg (fun x => avg (fun y : Bucket n => f (draw k x).1 (fun l => (draw k (y l)).1))) =
      avg (fun z => avg (f z)) := by
  let : ∀ b : Fin 11, Nonempty (Fin (Paths.radix b.val)) :=
    fun b => ⟨⟨0,(Paths.limits b.val).1⟩⟩
  let : Nonempty (Event.Other k) := ⟨(draw k (Classical.arbitrary Ticket)).2.2.2⟩
  let : Nonempty Column := ⟨(draw k (Classical.arbitrary Ticket)).2.2.1⟩
  have inner (z : Core k) :
      avg (fun y : Bucket n => f z (fun l => (draw k (y l)).1)) = avg (f z) := by
    change avg (fun y : Bucket n => f z (drawAll k (Fin n) y).1) = _
    rw [avgCongr (drawAll k (Fin n))]
    simp only [Equiv.apply_symm_apply]
    exact meanFirst _
  simp_rw [inner]
  rw [avgCongr (draw k)]
  simp only [Equiv.apply_symm_apply]
  exact meanFirst (fun z => avg (f z))

theorem projectedCoreBound (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (F : Core k → (Fin n → Core k) → ℚ)
    (bound : ∀ x y, ∑ r ∈ freeEnds k x y j p, freeCost k x y j p r ≤
      F (draw k x).1 (fun l => (draw k (y l)).1)) :
    census k hn hj p ≤ Load.unitCap k * avg (fun z => avg (F z)) := by
  refine le_trans (localCensus k hn hj p) ?_
  rw [←coreMean k F]
  exact mul_le_mul_of_nonneg_left (avgMono fun x => avgMono fun y => bound x y) (Load.capPos _)

#print axioms projectedCoreBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
