import Uniform2753ResidualCore
import Uniform2754ChainPrefixProofOpenGlobal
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






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}



open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows

def MomentCover (c : PooledRows.Cell) (j g : ℕ) (M : ℕ → ℚ) : Prop :=
  let n := c.2.val+1
  let k := c.1
  ∃ (I : Type) (A : Ticket → Bucket n → Prop) (s : Ticket → Finset I)
    (v : ∀ x, I → LateCount.Full.Population k n j x),
    (∀ b, Exposed k (j+1) (fun x => A x b)) ∧
    (∀ b x, byWidth j g k n b x → A x b) ∧
    (∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b) ∧
    (∀ d ≤ n, 0 ≤ M d) ∧
    (∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)

def openWeight (j : ℕ) (c : PooledRows.Cell) :=
  Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.scale c.1 c.2 *
    leafFactor (c.2.val+1) (j+1)

theorem openBound (lo : 32 ≤ j) (hi : j < 34) (pg : 0 < g) (small : g ≤ 28)
    (M : PooledRows.Cell → ℕ → ℚ)
    (cert : ∀ c ∈ PooledRows.eligible g, MomentCover c j g (M c))
    (L : Finset Boundary) (hL : ∀ n : ℕ, n ≤ 28 → ∀ k j,
       captures k n j g (L.filter (listedBoundary n))) :
    ∀ c ∈ PooledRows.eligible g, openItem j g c ≤ openWeight j c *
      ∑ u ∈ L, gapAmount g (confined (c.2.val+1) (M c)) u := by
  intro c hc
  obtain ⟨I,A,s,v,vis,need,cover,nn,up⟩ := cert c hc
  have h := localSections lo hi pg small vis need s v cover (M c) nn up
    (hL (c.2.val+1) (by omega) c.1 j)
  unfold openItem openWeight
  rw [mul_assoc, mul_comm (leafFactor _ _)]
  exact mul_le_mul_of_nonneg_left h (by
    unfold Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.scale Load.commonPrice Load.common
    positivity)
#print axioms openBound
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
