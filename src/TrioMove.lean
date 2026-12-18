import TrioMate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (u : ℕ) (p : Path)
theorem sameThrough {r : ℕ} (hr : r < 14) (x d : ℕ) (hd : d ≤ width u r)
    (ne : r=13 → d ≤ 2) :
    through u (tag p 0) r x d = through u (tag (swap p) 0) r x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [through,through,ih (by omega) (by omega),bitBefore p hr hd (by omega)]
theorem sameOwner {r : ℕ} (hr : r < 14) :
    ownerAt u (tag p 0) r = ownerAt u (tag (swap p) 0) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ownerAt,ownerAt,ih (by omega)]
    exact sameThrough u p (by omega) _ _ le_rfl (by omega)
theorem stays {r d : ℕ} (hr : r < 14) (hd : d ≤ width u r) (ne : r=13 → d ≤ 2) :
    pos u (tag p 0) r d = pos u (tag (swap p) 0) r d := by
  unfold pos
  rw [sameOwner u p hr,sameThrough u p hr _ d hd ne]
theorem staysSib {r d : ℕ} (hr : r < 14) (hd : d < width u r) (ne : ¬(r=13 ∧ d=2)) :
    endpoint u p r d = endpoint u (swap p) r d := by
  have w : width u 13 = 3 := rfl
  unfold endpoint RootPrice.sib
  rw [bitBefore p hr hd ne,stays u p hr hd.le (by intro h; subst r; omega)]

variable (i : Fin 31)
def addr (p : Path) := home i (pack p 0)
theorem addrVal : (addr i p).val =
    (2 * pos (U i) (tag p 0) 13 2 + Whole2049.bit (tag p 0) 13 2)%512 :=
  lastVal i (pack p 0) (0,0)
theorem addrFlip : (addr i (swap p)).val =
    (2 * pos (U i) (tag p 0) 13 2 + (1-Whole2049.bit (tag p 0) 13 2))%512 := by
  rw [addrVal,←stays (U i) p (r:=13) (d:=2) (by decide) (by exact Nat.le_succ _) (fun _ => le_rfl), bitFinal]
theorem reverses (q : Path) (h : addr i p = addr i q) : addr i (swap p) = addr i (swap q) := by
  have e := congrArg Fin.val h
  rw [addrVal,addrVal] at e
  apply Fin.ext
  rw [addrFlip,addrFlip]
  have b (w : Path) : Whole2049.bit (tag w 0) 13 2 < 2 := Nat.mod_lt _ (by decide)
  have := b p
  have := b q
  omega
theorem different : addr i p ≠ addr i (swap p) := by
  intro h
  have e := congrArg Fin.val h
  rw [addrVal,addrFlip] at e
  have : Whole2049.bit (tag p 0) 13 2 < 2 := Nat.mod_lt _ (by decide)
  omega
theorem sibling (x : Phys) : LastPair i x (mate x) := by
  refine ⟨different (liftPath x) i,fun _ a _ b c => staysSib (U i) _ a b c,?_,?_⟩
  · exact (addrFlip (liftPath x) i).symm
  · have h := (addrFlip (swap (liftPath x)) i).symm
    rw [swapTwice] at h
    exact h
#print axioms sibling
end
end Short2755.Primary.TrioCross
