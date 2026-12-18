import Uniform2754OrdinaryHistoryProbePickBandsPriced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def directRun (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) :
    ℕ → ℕ → (H → Status) → ℚ
  | 0 => fun a g => max 0 (∑ m ∈ first d,priced g u k 7 m (last u k C false ∅ a j m g))
  | p+1 => fun a g =>
      let b : Fin 11 := ⟨7-(p+1),by omega⟩
      priced g u k b ∅ (fun r =>
        directRun u k d C j p (max a (Paired.History2754Arrival.count g r))
          (afterwards b.val g defer r))

theorem directEq {j : Band} (direct : j.val < 3) (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (p a : ℕ) (g : H → Status) :
    run u k d C j p a false false g = directRun u k d C j p a g := by
  induction p generalizing a g with
  | zero =>
    simp only [run,directExit direct,pricedMask,directRun,avgConst]
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have eq (f : Bits 4) : step u b.val k (stencil b.val f) (run u k d C j p) false false g a =
        directRun u k d C j (p+1) a g := by
      rw [directStep direct,pricedStep,directRun]
      simp only [ih,b]
    rw [run]
    exact (congrArg avg (funext eq)).trans (avgConst ..)

def directRate (C : Costs) (cut : ℕ) (j : Band) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4,Load.unitCap k *
    Paired.normalized (Event.width k) false (fun _ _ _ =>
      directRun (Event.width k) cut d (C k (i.val+1) d) j 7 0)

theorem directBill (C : Costs) (cut : ℕ) {j : Band} (direct : j.val < 3) :
    bill C cut j = directRate C cut j := by
  funext k i
  simp only [bill,directRate,root,Paired.normalized,Paired.numerator,directEq direct]

#print axioms directBill
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
