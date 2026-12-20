import Uniform2754IncompleteGuardJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace GuardTile
open PhysicalRanks Partial
variable {H : Type} [Fintype H] [DecidableEq H]
open _root_.Uniform2754.IncompleteEndFold (lin cut44)
open _root_.Uniform2754.IncompleteRows (Row price)

def flags (s : Finset H) (i : H) := decide (i ∈ s)

theorem splitFlags (s : Finset H) :
    Partial.heads (flags s) = s.card ∧ Partial.edges (flags s) = Fintype.card H - s.card := by
  have m : univ.filter (fun i => flags s i = true) = s := by ext; simp [flags]
  have a := card_filter_add_card_filter_not (s:=univ) (fun i => flags s i = true)
  rw [m,card_univ] at a
  unfold Partial.heads Partial.edges
  rw [m]
  omega

def pool (H : Type) [Fintype H] [DecidableEq H] :=
  ∑ s : Finset H, (∏ j, if flags s j then (1:ℚ) else 6) * Partial.jointPrice (flags s)

theorem poolSum :
    pool H = ∑ d ∈ range (Fintype.card H+1),
      ((Fintype.card H).choose d : ℚ) * (6:ℚ)^(Fintype.card H-d) *
        firstCond d (Fintype.card H-d) := by
  have eq (s : Finset H) :
      (∏ j, if flags s j then (1:ℚ) else 6) * Partial.jointPrice (flags s) =
        (6:ℚ)^(Fintype.card H-s.card) * firstCond s.card (Fintype.card H-s.card) := by
    rw [jointCond,splitType (flags s) (fun b => if b then (1:ℚ) else 6),
      (splitFlags s).1,(splitFlags s).2]
    simp
  unfold pool
  simp_rw [eq]
  rw [←powerset_univ,sum_powerset_apply_card (fun d =>
    (6:ℚ)^(Fintype.card H-d) * firstCond d (Fintype.card H-d))]
  simp [nsmul_eq_mul,mul_assoc]

#print axioms poolSum
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
