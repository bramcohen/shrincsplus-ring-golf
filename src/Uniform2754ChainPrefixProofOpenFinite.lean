import Uniform2754ChainPrefixProofOpenStencil
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}


def confined (n : ℕ) (M : ℕ → ℚ) (d : ℕ) := if d ≤ n then M d else 0

theorem extendMoments {I : Type}
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (d : ℕ) :
    Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ confined n M d := by
  unfold confined
  split
  · exact upper d ‹_›
  rename_i h
  have no : (univ : Finset (Fin n)).powersetCard d = ∅ :=
    powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge h)
  simp [LateCount.Full.Population.price,orderedCost,subsetCost,no,avg]

def gapShifted (g d : ℕ) (M : ℕ → ℚ) :=
  Tilt.binomial (3*g+2) (fun r => M (d+r)) / 5^(g+1)

theorem splitStencil (g : ℕ) (u : Pattern) (M : ℕ → ℚ) :
    stencil g u M =
    (∏ z ∈ u.route.toFinset, tileRate (3*g+2) z) * (1/2:ℚ)^u.bits *
      gapShifted g u.degree M := by
  unfold stencil coefficient tileFee gapShifted Tilt.binomial
  rw [Int.toNat_natCast,← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro r _
  ring
#print axioms extendMoments
#print axioms splitStencil
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
