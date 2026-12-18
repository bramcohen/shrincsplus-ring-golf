import Uniform2754OrdinaryHistoryProbePickNetBoard
import Uniform2754OrdinaryHistoryProbePickFundedLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

def NetChecks (u n : ℕ) (d : Fin 4) (C : RowCost (Fin n)) : Prop :=
  ∀ (m : Paired.Mask) (g : Fin n → Status) (r : Fin n → Choice) (b : Fin n → Run),
    (∀ j,Wide.History2754.Witness.before (r j) d) →
    (∀ j,(r j).shape ∈ Paired.menu (g j) u 7) →
    (∀ j,b j = .dark → ¬ BatchData.active g r b j) →
    b ∈ Wide.available u 8 (afterwards 7 g defer r) → C m g r b < 1 →
    ∃ (s : Selection) (near far : BatchData.Board (Fin n)),
      BatchData.NumericMenus d m u g r b near far ∧
      BatchData.figure (r:=r) (b:=b) d n (Ordinary2754.cap n) m s near far ≤ C m g r b

theorem netChecks (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (net : NetChecks (Event.width k) n d C) : BoardChecks k n d C := by
  intro c m r b a width prior avail paid bill _ _ cheap
  rw [←width] at net
  have shapes (j : Fin n) : (r j).shape ∈ Paired.menu (a.g j) a.u 7 := by
    have small : ∀ x ∈ a.S j,((routeOf k x).site 0).val < a.u := by
      intro x _
      rw [width]
      exact x.1.isLt
    exact (Paired.advance a.hu a.hw small (by decide : 7 < 11) (a.old j)
      (a.sv j) (a.nv j) (a.mv j) (defer r j) (safeDefer r j)).1
  have away (j : Fin n) (dark : b j = .dark) : ¬ BatchData.active a.g r b j := by
    intro hj
    exact a.noDark ⟨j,hj⟩ (mem_filter.mpr ⟨mem_univ j,dark⟩)
  obtain ⟨s,near,far,cert,price⟩ := net m a.g r b prior shapes away avail cheap
  let q0 : Vector11 := fun i => ⟨0,by unfold radix;split <;> norm_num;split <;> norm_num⟩
  exact ⟨s,q0,a.normalizedBoards d q0 n (Ordinary2754.cap n) m s
    (a.funding paid bill) cert price⟩

def NetLedger (C : Costs) := ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
  (∀ m g r b,0 ≤ C k n d m g r b) ∧ NetChecks (Event.width k) n d (C k n d)

theorem net26 (C : Costs) (p : NetLedger C) {x : ℚ}
    (receipt : tableCost (posted C 26) ≤ x/10^6) :
    tableCost actualFour ≤ (x+123/1000)/10^6 := by
  refine four26 C ?_ receipt
  intro k n lo hi d
  obtain ⟨nn,check⟩ := p k n lo hi d
  exact ⟨nn,netChecks _ _ _ _ check⟩

#print axioms net26
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
