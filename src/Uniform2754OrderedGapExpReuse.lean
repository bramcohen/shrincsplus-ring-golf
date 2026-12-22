import Uniform2754OrderedGapSliceExp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


def rateWord (n u a rate : ℕ) :=
  Replay.pack 256 (Replay.weights rate (128*den u a)) (n+1)

variable {α : Type} (S : Finset α) (v : α → ℕ) (W : α → Paired.Window) (cut : α → ℕ)

def reuse (n u a : ℕ) :=
  ∑ j ∈ S, v j * (Replay.sliceExp (rateWord n u a (growthNum n u a (W j)))
    (cut j) (n-(W j).k-(W j).x+1) <<< (256*recentCount (W j)))

theorem reuse_eq (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (lim : ∀ j ∈ S, recentCount (W j) ≤ n) :
    reuse S v W cut n u a = delayed S v W cut n u a := by
  refine sum_congr rfl fun j hj => ?_
  have h : 0 < 128 * den u a := Nat.mul_pos (by decide) (validUnit hu ha).1
  have fit (d : ℕ) (_ : d < n+1) :
      Replay.weights (growthNum n u a (W j)) (128*den u a) d <
      _root_.Uniform2754.Small.Packed.Columns.base :=
    lt_of_le_of_lt (weights_limit _ _ h (growth_limit hu hn (lim j hj)) d) (by decide +kernel)
  rw [rateWord,Replay.sliceExp_pack _ (n+1) (cut j) (n-(W j).k-(W j).x+1) (by omega) fit,Nat.shiftLeft_eq,mul_comm _ (2^_)]
  rfl

#print axioms reuse_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
