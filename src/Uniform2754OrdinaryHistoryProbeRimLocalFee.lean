import Uniform2754OrdinaryHistoryProbeRimPointRecord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPayProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def which (u : StampKey w) := decide (pt u=incoming (w.site (stamp u)) true)

theorem identify (h : u ∈ primaryAt w t) :
    pt u=incoming (w.site (stamp u)) (which u) := by
  obtain ⟨d,e⟩ := mem_filter.mp h
  obtain ⟨_,k,m,g⟩ := liveMark.mp d
  rw [e,Nat.sub_self] at m g
  have y : pt u=incoming (w.site t) true ∨ pt u=incoming (w.site t) false := by
    simp only [pow_zero] at m
    interval_cases k
    · right
      rw [g]
      apply Fin.ext
      simp [mark,incoming]
    left
    rw [g]
    apply Fin.ext
    simp [mark,incoming] <;> omega
  rw [which,e]
  by_cases p : pt u=incoming (w.site t) true
  · rw [decide_eq_true p]
    exact p
  rw [decide_eq_false p]
  exact y.resolve_left p

def localTest (u : StampKey w) (z : Pattern u.val) (j : J) (q : Probe) :=
  if stamp u < 44 then
    required q ∧ atPoint ranks w (stamp u) (which u) (readDir u z) (z.1,j) q
  else atGuard ranks w u z.1 q

def localFee (u : StampKey w) (Q : Finset Probe) :=
  ∑ z : Pattern u.val,∑ j,if ∀ q ∈ Q,¬ localTest ranks u z j q then 0
    else v j / (2^(8-u.val.1.val) * 1020)

theorem feeEq (h : u ∈ primaryAt w t ∨ t=44 ∧ u ∈ activeAt w 44)
    (f : ∀ q ∈ Q,future t q) :
    Center.occupancy v Seam.Tree.full w ranks Q u = localFee v ranks u Q := by
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro j _
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun q => forall_congr' fun k => not_congr ?_
  rw [localTest]
  split
  · rename_i a
    rcases h with h|⟨_,h⟩
    · exact recordedPoint ranks a (identify h) z j (by rw [(mem_filter.mp h).2];exact f q k)
    exact False.elim (a.not_ge (liveMark.mp h).1)
  rename_i a
  apply recordedGuard ranks (le_of_not_gt a)
  have g : 44 ≤ t := by
    rcases h with h|h
    · rw [←(mem_filter.mp h).2];omega
    omega
  have p := f q k
  cases q <;> simp only [future] at p ⊢ <;> first | exact p | omega
#print axioms feeEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
