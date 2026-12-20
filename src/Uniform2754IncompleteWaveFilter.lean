import Uniform2754IncompleteWaveTensor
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
namespace EarlyCut
open _root_.Uniform2754.IncompleteLaw (Spec)
open _root_.Uniform2754.IncompleteWord (tensor freshOn)
open _root_.Uniform2754.IncompleteEndFold (tableOf freshLaw)

def filterPrice (sel : ℕ → Bool) (j : ℕ) : ℚ≥0 × ℚ≥0 :=
  if sel j then (1,1) else (0,0)

theorem filterLaw (p : ℕ → ℚ≥0) (sel : ℕ → Bool) :
    freshLaw p (fun j => (filterPrice sel j).1) 0 false = freshOn p sel := by
  funext m s
  simp only [freshLaw,Bool.false_eq_true,if_false,zero_add,freshOn]
  apply sum_congr rfl
  intro j _
  cases h : sel j <;> simp [filterPrice,h]

def tableAt (S : Spec) (sel : ℕ → Bool) (k n M I : ℕ) :=
  tableOf S (filterPrice sel) 0 false k n M I 0

theorem tableSimple (S : Spec) (sel : ℕ → Bool) (k n M I : ℕ) :
    tableAt S sel k n M I =
      ∑ j ∈ range S.count, simple (S.comp j) (S.fee j) sel k n M I := by
  have eq (i : ℕ) : (filterPrice sel i).2 = (filterPrice sel i).1 := by
    unfold filterPrice
    split <;> rfl
  simp only [tableAt,tableOf,simple,eq,filterLaw]

def earlyTable (S : Spec) (good : Bool) (M k n I : ℕ) :=
  _root_.Uniform2754.IncompleteWord.table (range S.count) S.comp S.fee good M k n I

theorem goodEq (S : Spec) (M k n I : ℕ) (small : M < 16) :
    earlyTable S true M k n I = tableAt S (clean (M%8)) k n M I := by
  unfold earlyTable _root_.Uniform2754.IncompleteWord.table
  rw [tableSimple]
  exact sum_congr rfl fun j _ => tensorGood (S.comp j) (S.fee j) (M%8) k n M I (keepLow M small)

theorem allEq (S : Spec) (M k n I : ℕ) (small : M < 16) :
    earlyTable S false M k n I + earlyTable S true M k n I =
      tableAt S every k n M I := by
  unfold earlyTable _root_.Uniform2754.IncompleteWord.table
  rw [←sum_add_distrib,tableSimple]
  exact sum_congr rfl fun _ _ => tensorAll _ _ _ _ _ _ _ (keepLow M small)

#print axioms goodEq
#print axioms allEq
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
