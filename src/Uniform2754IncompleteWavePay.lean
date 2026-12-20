import Uniform2754IncompleteWaveRefine
import Uniform2754IncompleteWaveBoxes
import Uniform2754IncompleteTerminalTargetAverage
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots Row)
namespace Itinerary
variable {k : Fin 3} {B : ℕ} {R : Roots}

theorem bookOfRefinements (ok : Terminal.Rates R) (check : SeedChecks)
    (branch : B = 28 ∨ B = 32) (small : n ≤ 28) (bound : Refinements R k n B) :
    Nonempty (Book (Packet n) k n B) := by
  have stop : B ≤ 32 := by omega
  apply ((design k branch small).catalog stop).book
  intro A s L h
  have facts (p) (hp : p ∈ A) : occurs k B p ∧ p.1.own = s ∧ p.1.late = L := h p hp
  have maps (p) (hp : p ∈ A) : stem B p.2 ∈ words (44-B) := by
    obtain ⟨r,b,_,e⟩ := (facts p hp).1
    rw [←e,stemEq stop]
    exact wordsMem (readBitsOk ..).1
  change (∑ p ∈ A, (offer k B p).amount s) ≤ _
  rw [←sum_fiberwise_of_maps_to maps]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (prefixMass (44-B))
    (show 0 ≤ (bill B (s.card-L.card) L.card : ℚ) by positivity)).trans_eq (one_mul _))
  rw [sum_mul]
  refine sum_le_sum fun bs _ => fixedStem ok check branch small bound s L bs _ ?_
  intro p hp
  obtain ⟨m,e⟩ := mem_filter.mp hp
  obtain ⟨a,u,v⟩ := facts p m
  exact ⟨a,u,v,e⟩

theorem paysCut (A : Row t) (branch : B = 28 ∨ B = 32) (small : n ≤ 28)
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    (ok : Terminal.Rates A.roots) (check : SeedChecks)
    (bound : Refinements A.roots k n B) : PaysCut A k n B := by
  obtain ⟨book⟩ := bookOfRefinements ok check branch small bound
  exact book.paysCut A branch mono c

#print axioms paysCut
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
