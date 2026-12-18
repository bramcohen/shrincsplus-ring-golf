import Uniform2753RangesCore
import Uniform2754ChainPrefixProofIndexSlice
/- Bounded-memory page certificates. Each piece proves the existing
   `rangeOK b P a d = true` for its own rows; `acceptPieces` composes them into the
   same `Accepted b P` that `acceptRange` gives for a one-shot check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Uniform2753.Ranges

theorem rangeOK_eq (b : Block) (P : PartialPage) (j d : ℕ) :
    rangeOK b P j d = rangeAll (atOffset b P) j d := rfl

theorem rangeOK_pieces {b : Block} {P : PartialPage} {j : ℕ} (ds : List ℕ)
    (h : _root_.Uniform2753.Ranges.Pieces (rangeOK b P) j ds) : rangeOK b P j ds.sum = true :=
  rangeAll_pieces (f := atOffset b P) ds h

/-- Any partition of the page rows into consecutive checked pieces. -/
theorem acceptPieces {b : Block} {P : PartialPage} (ds : List ℕ)
    (len : ds.sum = b.fine.len + b.pool.len) (h : _root_.Uniform2753.Ranges.Pieces (rangeOK b P) 0 ds) :
    Accepted b P := by
  apply acceptRange
  rw [← len]
  exact rangeOK_pieces ds h

/-- The same with pieces checked by the structural recursion `allFrom`. -/
theorem acceptFrom {b : Block} {P : PartialPage} (ds : List ℕ)
    (len : ds.sum = b.fine.len + b.pool.len) (h : _root_.Uniform2753.Ranges.Pieces (allFrom (atOffset b P)) 0 ds) :
    Accepted b P :=
  acceptPieces ds len (pieces_allFrom ds h)

#print axioms acceptPieces
#print axioms acceptFrom
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
