import Uniform2754OrdinaryHistoryProbePickAgainst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] in
theorem remainIff (S U V : Finset H) :
    U ⊆ S \ V ↔ U ⊆ S ∧ Disjoint U V := by
  constructor
  · intro h
    exact ⟨fun _ hi => (mem_sdiff.mp (h hi)).1,
      disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (h hi)).2)⟩
  exact fun ⟨a,b⟩ _ hi => mem_sdiff.mpr ⟨a hi,disjoint_left.mp b hi⟩

theorem remain {A B : Chart} {X Y : Finset Wide.Ticket} (a : respects A X)
    (b : respects B Y) (sep : Disjoint X Y) (v : A.D ↪ H)
    (x : A.D → Wide.Ticket) (hx : x ∈ Fintype.piFinset A.menu)
    (S : Finset H) (f : Gain H) :
    actual S (account (writeAt v x) f) B =
      actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) B := by
  have e : available B.D (S \ univ.image v) =
      (available B.D S).filter (fun u : B.D ↪ H => Disjoint (univ.image u) (univ.image v)) := by
    ext u
    rw [available,available,mem_filter,mem_filter,mem_filter,remainIff]
    exact (and_assoc).symm
  unfold actual roleSum
  rw [e,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : Disjoint (univ.image u) (univ.image v)
  · rw [if_pos h]
    apply sum_congr rfl
    intro y hy
    exact if_pos ((separatePay a b sep v u x y hx hy).mpr h)
  rw [if_neg h]
  apply sum_eq_zero
  intro y hy
  exact if_neg (fun t => h ((separatePay a b sep v u x y hx hy).mp t))

#print axioms remain
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
