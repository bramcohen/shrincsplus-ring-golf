import Uniform2754IncompleteTerminalLedgerPrice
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
namespace Terminal
variable {K V : Finset (Fin n)} {x : Fin n → Choice} {paid : Bool}

theorem legalSmall (h : legal K V paid x) : ∀ i ∈ K ∪ V, (x i).2 < 16 := by
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact mem_range.mp (mem_product.mp (h.1 i a)).2
  exact mem_range.mp (mem_product.mp (h.2 i a)).2

namespace Ledger
variable {c : Ledger n} {B : ℕ} {S U : Finset (Fin n)} {bs : List Bool}

def matchFirst (c : Ledger n) (B : ℕ) (m : MaskRow S) :=
  B = 36 → aligned c.early c.first.runs m

def matchLast (c : Ledger n) (l : MaskRow S) := aligned c.late c.last.runs l

theorem Valid.centersSub (h : c.Valid B bs S U) (branch : B = 36 ∨ B = 40) :
    c.centers ⊆ S := by
  rcases branch with b|b
  · rw [(h.one b).2.2,Entry.next,empty_union]
    exact (filter_subset ..).trans (h.one b).1.arrivals
  exact (h.pay b).2

theorem Valid.lateSub (h : c.Valid B bs S U) (branch : B = 36 ∨ B = 40) :
    c.late ⊆ S := by
  apply union_subset (h.centersSub branch)
  refine h.two.arrivals.trans ?_
  unfold left
  split
  · exact sdiff_subset.trans sdiff_subset
  exact sdiff_subset

theorem Valid.firstMean (h : c.Valid B bs S U) :
    maskMean (fun m : MaskRow S => Masks.ind (c.matchFirst B m)) = c.firstPrice B := by
  by_cases eq : B = 36
  · have small := legalSmall (h.one eq).1.mem
    rw [empty_union] at small
    simp only [matchFirst,eq,true_implies,firstPrice,if_true]
    exact maskPriceEq (h.one eq).1.arrivals _ small
  simp only [matchFirst,eq,false_implies,firstPrice,if_false,Masks.ind,if_true]
  exact maskConst S

theorem Valid.lastMean (h : c.Valid B bs S U) (branch : B = 36 ∨ B = 40) :
    maskMean (fun l : MaskRow S => Masks.ind (c.matchLast l)) = c.lastPrice :=
  maskPriceEq (h.lateSub branch) _ (legalSmall h.two.mem)

#print axioms Valid.firstMean
#print axioms Valid.lastMean
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
