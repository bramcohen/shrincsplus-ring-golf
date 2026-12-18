import Uniform2754OrdinaryHistoryProbeRimCanon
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

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem canonTest {A B : Finset Probe}
    (q : ∀ y ∈ Q,y ∈ A ↔ tag y ∈ B) :
    (∀ y ∈ Q,y ∉ A) ↔ (∀ y ∈ canon Q,y ∉ B) := by
  rw [canon,forall_mem_image]
  exact forall_congr' fun y => forall_congr' fun h => not_congr (q y h)

theorem monoUse (need : ∀ q ∈ S,required q) (sub : Q ⊆ S)
    (h : ∀ q ∈ Q,future (stamp u) q) :
    Center.occupancy v S w ranks Q u =
      Center.occupancy v Seam.Tree.full w ranks (canon Q) u := by
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro j _
  have k := canonTest (Q:=Q) (fun q hq => tagPrimary (w:=w) (u:=u) ranks z j
    (need q (sub hq)) (sub hq) (h q hq))
  simp only [k]

theorem primaryEq (need : ∀ q ∈ S,required q) (sub : Q ⊆ S)
    (h : ∀ q ∈ Q,future t q) :
    pairBill v ranks S w t U Q =
      pairBill v ranks Seam.Tree.full w t U (canon Q) := by
  apply sum_congr rfl
  intro u hu
  have p : ∀ q ∈ Q,future (stamp u) q := by rw [(mem_filter.mp hu).2];exact h
  rw [billed,billed,monoUse v ranks need sub p]

omit [Fintype J] in
theorem surviveEq {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (need : ∀ q ∈ S,required q) (sub : Q ⊆ S) :
    survive ranks S w c j Q = survive ranks Seam.Tree.full w c j (canon Q) := by
  apply prod_congr rfl
  intro i _
  refine congrArg (fun z : Finset Center.Word => (z.card:ℚ)) ?_
  ext b
  simp only [Center.silentWords,mem_filter]
  exact and_congr_right fun _ =>
    canonTest fun q hq => tagCenter ranks w b _ _ (need q (sub hq)) (sub hq)
#print axioms primaryEq
#print axioms surviveEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
