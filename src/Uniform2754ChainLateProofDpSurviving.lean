import Uniform2754ChainLateProofDpResolve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

def surviving (U : Finset (Sample n j)) (t : ℕ) (C S : Finset (Fin n)) :=
  U.filter fun d => surviveSet t C d = S

theorem pay_survivors (R : Sample n j → E → Prop) (cost : E → ℚ)
    (U : Finset (Sample n j)) (t : ℕ) (C : Finset (Fin n)) (w : ℚ) (v : Finset (Fin n) → ℚ)
    (part : ∀ S ⊆ C, Pays R cost (surviving U t C S) (w * (v S / 2^C.card))) :
    Pays R cost U (w * ((∑ S ∈ C.powerset, v S) / 2^C.card)) := by
  rw [Finset.sum_div,mul_sum]
  apply Pays.sum C.powerset (surviving U t C)
  · intro d m
    exact ⟨_,mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨m,rfl⟩⟩
  · exact fun S s => part S (mem_powerset.mp s)

#print axioms pay_survivors
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
