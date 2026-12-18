import SiblingTrace
import BillRoll
namespace Short2755.Primary.Trio.Track
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem unchanged (v : Path) (n : ℕ) (hn : n < 42) : edge v n = edge (TrioCross.swap v) n := by
  obtain ⟨r,d,hr,hd,e⟩ := locateAux n 14 le_rfl (by rw [endOffset]; omega)
  have ne : ¬(r = 13 ∧ d = 2) := by
    rintro ⟨rfl,rfl⟩
    have : offset 13 = 41 := by decide
    omega
  subst n
  apply Prod.ext <;> apply Fin.ext
  · exact (actual v r d hr hd).symm.trans ((stays 16 v hr hd.le
      (by intro t; subst r; change d < 3 at hd; omega)).trans (actual _ _ _ hr hd))
  · exact (wireBit v hr hd).symm.trans ((bitBefore v hr hd ne).trans (wireBit _ hr hd))

theorem bucketSwap (x : Phys) (w v : Path) :
    bucket x w (TrioCross.swap v) ↔ bucket x w v := by
  have e : cut x (TrioCross.swap v) = cut x v := by
    ext n : 1
    by_cases hn : n < 42
    · simp only [cut,unchanged v n hn]
    · simp [cut,hn]
  unfold bucket
  rw [e]
  rfl

def touches (i : Fin 31) (x : Phys) (v : Path) :=
  addr i v = dest i x ∨ addr i v = dest i (mate x)
def contactRate (i : Fin 31) (x : Phys) (e : Path → Prop) : Rate :=
  (umean Path (fun v => if e v ∧ ¬touches i x v then 1 else 0),
   umean Path (fun v => if e v ∧ touches i x v then 1 else 0))

theorem doubleHit (i : Fin 31) (hi : layer i = 0) (x : Phys) (w : Path) :
    (contactRate i x (bucket x w)).2 = 2 * (physicalRate x (bucket x w)).2 := by
  let f := fun v : Path => if bucket x w v ∧ addr i v = dest i x then (1:ℚ) else 0
  let flip : Path ≃ Path := ⟨TrioCross.swap,TrioCross.swap,swapTwice,swapTwice⟩
  have p : umean Path f = (physicalRate x (bucket x w)).2 := by
    unfold physicalRate
    apply umean_congr
    intro v
    simp only [f,addr,activeBit hi]
  have q : umean Path (fun v => f (TrioCross.swap v)) = umean Path f := by
    unfold umean
    exact congrArg (fun z : ℚ => z / (Fintype.card Path : ℚ)) (Equiv.sum_comp flip f)
  rw [←p,two_mul,←show umean Path f + umean Path (fun v => f (TrioCross.swap v)) =
    umean Path f + umean Path f by rw [q],←umean_add]
  unfold contactRate
  apply umean_congr
  intro v
  simp only [f,bucketSwap,flipped,touches]
  have ne := (TrioCross.sibling i x).distinct
  split_ifs <;> grind

#print axioms doubleHit
end
end Short2755.Primary.Trio.Track
