import Uniform2754CompleteBridge
import Uniform2754CompleteInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary

open Reentry.Partial Reentry.Paired
variable {g : List Tile} {p : Fin 44} {m : Fin 9}

def routedPrice (k : Fin 3) (n : ℕ) (p : Fin 44) (g : List Tile) :=
  if ok : g.length ≤ n ∧ 0 < n ∧
      ∃ i : Fin g.length, g.get i = (generation g,size (generation g)) then
    avg (fee k p ok.1 ok.2.1
      (routedScore (Fin.castLEEmb ok.1 ok.2.2.choose) p (generation g) k))
  else 0

theorem routedPriceBound (short : m.val < 8) (mem : g ∈ filtered k n p.val m)
    (last : p.val+1+generation g < 44) :
    avg (drawPrice k n p.val g) ≤ routedPrice k n p g := by
  obtain ⟨sz,gen,near⟩ := nearSlot mem short
  unfold routedPrice
  by_cases h : g.length ≤ n
  · have hn : 0 < n := by omega
    have key := List.mem_iff_get.mp (List.mem_of_getLast? near)
    rw [dif_pos ⟨h,hn,key⟩]
    exact routedCost (mem_filter.mp mem).2.1 last (by omega) h hn key.choose key.choose_spec
  rw [dif_neg (fun z => h z.1)]
  change avg (fun x => drawPrice k n p.val g x) ≤ 0
  simp only [drawPrice,dif_neg h,avgConst,le_refl]

def routeTotal (k : Fin 3) (n : ℕ) (p : Fin 44) (m : Fin 9) :=
  Load.unitCap k * ∑ g ∈ filtered k n p.val m, routedPrice k n p g

theorem routeSum (short : m.val < 8) (last : p.val+1+(m.val+1) < 44) :
    Load.unitCap k * avg (fun x => ∑ g ∈ filtered k n p.val m, drawPrice k n p.val g x) ≤
      routeTotal k n p m := by
  unfold routeTotal
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [LateCount.meanSum]
  apply sum_le_sum
  intro g mem
  have gen := (nearSlot mem short).2.1
  exact routedPriceBound short mem (by omega)

theorem routedPiece (short : m.val < 8) (last : p.val+1+(m.val+1) < 44) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤
      routeTotal k n p m :=
  (filteredPrice p.isLt m (Or.inl short)).trans (routeSum short last)

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open CompleteInvoice

def routeCell (i : Fin 25) (j : Fin 44) (k : Fin 3) (m : Fin 8) :=
  10^6 * Load.commonPrice k (interiorLoad i) *
    routeTotal k ((interiorLoad i).val+1) j m.succ

theorem orderedCell (i : Fin 25) (j : Fin 44) (hj : inRange j) (k : Fin 3)
    (m : Fin 8) (small : m.val < 7) :
    CompleteInvoice.charge i j k m ≤ routeCell i j k m := by
  have inside : Ordinary2754.interior j.val := ⟨hj.1,hj.2.trans (by decide)⟩
  have short : m.succ.val < 8 := by rw [Fin.val_succ];omega
  have last : j.val+1+(m.succ.val+1) < 44 := by have := hj.2;omega
  unfold CompleteInvoice.charge routeCell
  exact mul_le_mul_of_nonneg_left ((orderedGroup inside m small).trans (routeSum short last))
    (by unfold Load.commonPrice Load.common;positivity)

#print axioms routedPiece
#print axioms orderedCell
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
