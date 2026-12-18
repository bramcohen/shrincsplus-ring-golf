import Uniform2754OrdinaryHistoryProbeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {n : ℕ}

abbrev Roster (n : ℕ) := Bucket n × Ticket
abbrev Panel (n : ℕ) (i : Fin 11) := (Fin n → Fin (radix i.val)) × Fin (radix i.val)
abbrev Panels (n : ℕ) := ∀ i : Fin 11,Panel n i

def panelRead (a : Roster n) : Panels n :=
  fun i => (fun h => (Paths.splitRanks (a.1 h).2).1 i,(Paths.splitRanks a.2.2).1 i)
def panelSet (a : Roster n) (w : Panels n) : Roster n :=
  (fun h => reticket (a.1 h) (fun i => (w i).1 h),reticket a.2 (fun i => (w i).2))

theorem swapPanels (a : Roster n) (w : Panels n) :
    (panelSet (panelSet a w) (panelRead a),panelRead (panelSet a w)) = (a,w) := by
  apply Prod.ext
  · simp only [panelSet,panelRead,reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  funext i
  simp only [panelRead,panelSet,reticket,Equiv.apply_symm_apply,Prod.mk.eta]

def switchPanels (n : ℕ) : Roster n × Panels n ≃ Roster n × Panels n where
  toFun x := (panelSet x.1 x.2,panelRead x.1)
  invFun x := (panelSet x.1 x.2,panelRead x.1)
  left_inv x := swapPanels x.1 x.2
  right_inv x := swapPanels x.1 x.2

theorem panelAverage (F : Roster n → ℚ) :
    avg F = avg fun a => avg fun w => F (panelSet a w) := by
  have e := avgCongr (switchPanels n) (fun z => F z.1)
  have : Nonempty (Panels n) :=
    ⟨fun i => (fun _ => ⟨0,(Paths.limits i.val).1⟩,⟨0,(Paths.limits i.val).1⟩)⟩
  rw [avgProd (A:=Roster n) (B:=Panels n),avgProd (A:=Roster n) (B:=Panels n)] at e
  simp_rw [avgConst] at e
  exact e

theorem panelProduct (F : ∀ i,Panel n i → ℚ) :
    (avg fun w : Panels n => ∏ i,F i (w i)) = ∏ i,avg (F i) := by
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum F]
  simp only [Panels,Fintype.card_pi,Nat.cast_prod]

#print axioms panelProduct
#print axioms panelAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
