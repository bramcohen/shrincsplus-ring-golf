import Uniform2754CompleteAuxiliary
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

theorem beforeCode (hi : d < 46) (early : t < d)
    (x : Ticket) (out : Bool) (z : Ticket × Ticket) :
    Event.turn (couple j d x out z).2 t = Event.turn z.2 t := by
  have ht := early.trans hi
  simp only [couple,exchange,readCode _ _ _ _ ht,if_neg (not_le.mpr early),
    graftDir _ _ _ ht,if_neg (by omega : ¬d-1 < t)]
  unfold twins
  split
  · rw [graftDir _ _ _ ht,if_neg (by omega)]
  rfl

theorem samePattern {u l : ℕ} (lo : j+1+l ≤ d) (hi : d < 46)
    (x : Ticket) (out : Bool) (z : Ticket × Ticket) :
    pattern j u l (couple j d x out z).2 ↔ pattern j u l z.2 := by
  unfold pattern
  refine forall_congr' fun i => forall_congr' fun h => ?_
  rw [beforeCode hi (by omega),beforeCode hi (by omega)]

def pin (j u l : ℕ) (z : Ticket × Ticket) := (z.1,force j u l z.2)

theorem pinSum {u l : ℕ} (hi : j+1+l ≤ 46) (H : Ticket → Prop)
    (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (pin j u l z)) =
      2^l * ∑ z ∈ pool H, if pattern j u l z.2 then F z else 0 := by
  rw [pool,sum_product,sum_product,mul_sum]
  exact sum_congr rfl fun a _ => (resample j u l (fun v => F (a,v)) hi).symm

/-- Condition the auxiliary ticket on any prescribed run ending before
the exchange. This includes every stopping branch, with no additional
factor at the common child. -/
theorem coupledRun {u l : ℕ} (lo : j+1+l ≤ d) (hi : d < 46)
    (stable : Exposed k d H) (x : Ticket) (out : Bool) (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (couple j d x out (pin j u l z))) =
      ∑ z ∈ pool H, F (pin j u l z) := by
  have lim : j+1+l ≤ 46 := by omega
  refine (pinSum (u:=u) lim H (fun z => F (couple j d x out z))).trans ?_
  rw [pinSum lim H F]
  apply congrArg ((2:ℚ)^l * ·)
  simpa only [samePattern lo hi] using coupleSum (show j < d by omega) hi stable x out
    (fun z => if pattern j u l z.2 then F z else 0)

#print axioms coupledRun
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
