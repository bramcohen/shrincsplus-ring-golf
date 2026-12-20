import Uniform2754IncompleteWaveTrace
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
open Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)

abbrev Record (k n : ℕ) := Σ _ : ℕ, Tagged Choice (Chain Choice k) n

def records (S : Spec) (k n : ℕ) : Finset (Record k n) :=
  (range S.count).sigma fun j => (histories S (filterPrice every) 0 false k n j).items

def value (S : Spec) (sel : ℕ → Bool) (k n M I : ℕ) (z : Record k n) : ℚ :=
  (((histories S (filterPrice sel) 0 false k n z.1).read z.2).atState M I 0 : ℚ≥0)

theorem valueSum (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (sel : ℕ → Bool) (k n M I : ℕ) :
    ∑ z ∈ records S k n, value S sel k n M I z =
      (n.factorial : ℚ) * (tableAt S sel k n M I : ℚ) := by
  have eq : records S k n =
      (range S.count).sigma fun j => (histories S (filterPrice sel) 0 false k n j).items := by
    unfold records histories
    exact congrArg (fun h => (range S.count).sigma h)
      (funext fun j => (sameItems _ (S.comp j) sel n).symm)
  rw [eq,sum_sigma,tableAt,←NNRat.cast_natCast,←NNRat.cast_mul,←historiesTable S hc hr]
  simp only [value,FamilyOf.mass,Terminal.distribution,NNRat.cast_sum]

def partValue (S : Spec) (good : Bool) (k n M I : ℕ) (z : Record k n) :=
  let x := value S (clean (M%8)) k n M I z
  if good then x else value S every k n M I z - x

theorem partNN (S : Spec) (good : Bool) (k n M I : ℕ) (z : Record k n) :
    0 ≤ partValue S good k n M I z := by
  unfold partValue
  dsimp only
  split
  · unfold value; positivity
  apply sub_nonneg.mpr
  exact NNRat.cast_le.mpr ((belowNew (incoming (old (S.comp z.1)) (S.fee z.1) k)
    (S.comp z.1) (clean (M%8)) n z.2).atState M I 0)

theorem partSum (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (good : Bool) (k n M I : ℕ) (hm : M < 16) :
    ∑ z ∈ records S k n, partValue S good k n M I z =
      (n.factorial : ℚ) * (earlyTable S good M k n I : ℚ) := by
  cases good
  · simp only [partValue,Bool.false_eq_true,if_false,sum_sub_distrib,valueSum S hc hr,
      ←goodEq S M k n I hm,←allEq S M k n I hm,NNRat.cast_add]
    ring
  simp only [partValue,if_true,valueSum S hc hr,goodEq S M k n I hm]

#print axioms partNN
#print axioms partSum
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
