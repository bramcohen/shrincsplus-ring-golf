import Uniform2752LocalFourInvoice
import Uniform2754OrdinaryHistoryProbePickCertified
import Uniform2754OrdinaryHistoryProbePickNetBoard

/-! Statement and proofs; built by the lead before landing.

LocalFour section 3: from the packet bound to the amount. `PacketPaid` says the sum of the packets
over all named assignments is at most a value, `PacketMenus` is `PricedMenus` with that statement
in place of `Accepted`, and `amountBound1` and `certified1` are `amountBound` and `certified` for it.
`NumericMenus1` is `NumericMenus` with `numericBound1`, and `normalizedBoards1` scales it by the
product of the final masses using `numericEarned1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}

open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

def PacketPaid {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart) (value : ℚ) : Prop :=
  (∑ x : Named D early.D late.D r b,packet r b early late
    (restored d a.Z a.indexing a.centers q0 root score) x) ≤ value

structure PacketMenus (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.PacketPaid (D:=t.D) d q0 (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.PacketPaid (D:=Unit ⊕ t.D) d q0 (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B (far x t A B)

theorem amountBound1 {near far : Board H} (cert : a.PacketMenus d q0 m near far) :
    PhysicalSum.amount (r:=r) (b:=b) d a.Z a.indexing a.centers q0 Q z m s ≤
      figure (r:=r) (b:=b) d Q z m s near far := by
  apply Reentry.avgMono
  intro x
  unfold contest
  dsimp only
  apply add_le_add
  · apply scoreMono
    intro t
    exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
      _ (near x t) (fun A B hA hB => cert.plain x t A B ⟨hA,hB⟩)
  apply scoreMono
  intro t
  exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
    _ (far x t) (fun A B hA hB => cert.shifted x t A B ⟨hA,hB⟩)

theorem certified1 {near far : Board H} (cert : a.PacketMenus d q0 m near far)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s near far := by
  refine le_trans ?_ (a.amountBound1 d q0 Q z m s cert)
  exact PhysicalSum.physical (r:=r) d a.Z a.indexing a.centers q0 a.noDark
    (fun _ => rfl) Q z m s R sub prior hq valid
    (fun x hx j => a.mv j _ (a.sz j (Fintype.mem_piFinset.mp (sub hx) j)))
    (fun x hx j => a.mz j _ (Fintype.mem_piFinset.mp (sub hx) j))

structure NumericMenus1 (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)
    (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound1 (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound1 (D:=Unit ⊕ t.D) d (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B u g r b (far x t A B)

theorem normalizedBoards1 (size : Fintype.card H ≤ 78) (funded : a.Funded) {near far : Board H}
    (cert : NumericMenus1 d m a.u a.g r b near far) {price : ℚ}
    (total : figure (r:=r) (b:=b) d Q z m s near far ≤ price) :
    ∃ l h : Board H,a.PacketMenus d q0 m l h ∧
      figure (r:=r) (b:=b) d Q z m s l h ≤ (∏ j,a.N j)*price := by
  let c := ∏ j,a.N j
  have pos : 0 ≤ c := prod_nonneg fun j _ => (a.endPositive j).le
  refine ⟨scaleBoard c near,scaleBoard c far,⟨?_,?_⟩,?_⟩
  · intro x t A B h
    exact a.numericEarned1 d q0 _ _ A B size funded (cert.plain x t A B h)
  · intro x t A B h
    exact a.numericEarned1 d q0 _ _ A B size funded (cert.shifted x t A B h)
  rw [figureScale _ _ _ _ _ _ _ pos]
  exact mul_le_mul_of_nonneg_left total pos

#print axioms amountBound1
#print axioms certified1
#print axioms normalizedBoards1
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
