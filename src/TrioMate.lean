import TrioSibling
import TrioInflated
import RepairGeometry
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
abbrev Leaves := (r : Fin 14) → Terminal.L r.castSucc
abbrev Last := Terminal.L (Fin.last 13).castSucc
def changeBit (x : Last) : Last := ⟨2*(x.val/2)+(1-x.val%2),by
  have hh : x.val < 8 := x.isLt
  change _ < 8
  omega⟩
def flipLast (a : Leaves) : Leaves := Fin.snoc (α:=fun r : Fin 14 => Terminal.L r.castSucc)
  (Fin.init a) (changeBit (a (Fin.last 13)))
theorem flipEq (a : Leaves) : flipLast a (Fin.last 13) = changeBit (a (Fin.last 13)) := by
  simp only [flipLast,Fin.snoc_last]
theorem initEq (a : Leaves) : Fin.init (flipLast a) = Fin.init a := by
  simp only [flipLast,Fin.init_snoc]
theorem flipTwice (a : Leaves) : flipLast (flipLast a) = a := by
  have e (x : Last) : changeBit (changeBit x) = x := by apply Fin.ext; unfold changeBit; dsimp; omega
  unfold flipLast
  rw [Fin.init_snoc,Fin.snoc_last,e,Fin.snoc_init_self]
def mate (p : Phys) : Phys := (p.1,flipLast p.2)
def swap (p : Path) : Path := (p.1,flipLast p.2)
theorem swapTwice (p : Path) : swap (swap p) = p := by simp only [swap,flipTwice]
theorem mateKey (p : Phys) : frontKey 2 p = frontKey 2 (mate p) := by
  unfold frontKey mate
  simp only [initEq,flipEq,Prod.mk.injEq,true_and]
  change (p.2 (Fin.last 13)).val/2 = (changeBit (p.2 (Fin.last 13))).val/2
  unfold changeBit; dsimp; omega

theorem pathLeaf (p : Path) (s : Fin 14) :
    (tag p 0).leaf s.val = (p.2 s).val := by
  have e : (tag p 0).lf s.castSucc = p.2 s := by
    simp only [tag,Terminal.attach,Fin.snoc_castSucc]
    rfl
  rw [Choice.leaf,dif_pos (show s.val < 15 by omega)]
  exact congrArg Fin.val e

theorem lastLeaf (p : Path) : (tag p 0).leaf 13 = (p.2 (Fin.last 13)).val :=
  pathLeaf p (Fin.last 13)

theorem bitBefore (p : Path) {u r d : ℕ} (hr : r < 14) (hd : d < width u r)
    (ne : ¬ (r=13 ∧ d=2)) :
    Whole2049.bit (tag p 0) (code u r) d = Whole2049.bit (tag (swap p) 0) (code u r) d := by
  unfold Whole2049.bit
  by_cases h : r=13
  · subst r
    change d < 3 at hd
    change (tag p 0).leaf 13 / 2^(3-(d+1))%2 = (tag (swap p) 0).leaf 13 / 2^(3-(d+1))%2
    rw [lastLeaf p,lastLeaf (swap p)]
    change _ = (flipLast p.2 (Fin.last 13)).val / 2^(3-(d+1))%2
    rw [flipEq]
    unfold changeBit
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> norm_num <;> omega
  have hs : code u r < 13  := by
    unfold code; split <;> try split_ifs
    all_goals omega
  let s : Fin 13 := ⟨code u r,hs⟩
  have e : (tag p 0).leaf (code u r) = (tag (swap p) 0).leaf (code u r) := by
    exact (pathLeaf p s.castSucc).trans ((congrArg Fin.val (congrFun (initEq p.2).symm s)).trans
      (pathLeaf (swap p) s.castSucc).symm)
  rw [e]

theorem bitFinal (p : Path) :
    Whole2049.bit (tag (swap p) 0) 13 2 = 1 - Whole2049.bit (tag p 0) 13 2 := by
  change (tag (swap p) 0).leaf 13 / 1%2 = 1 - (tag p 0).leaf 13 / 1%2
  rw [lastLeaf p,lastLeaf (swap p)]
  change (flipLast p.2 (Fin.last 13)).val / 1%2 = _
  rw [flipEq]
  unfold changeBit; dsimp; omega
#print axioms bitBefore
end
end Short2755.Primary.TrioCross
