import Uniform2754OrderedGapExpStack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


def cachedOmission (n u a : ℕ) (w : Paired.Window) (cut : ℕ) :=
  let word := Replay.cachedStack (128*den u a) 73 (growthNum n u a w)
  Replay.sliceExp word cut (n-w.k-w.x+1) <<< (256*recentCount w)

theorem cachedOmission_eq (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (lim : recentCount w ≤ n) (cut : ℕ) :
    cachedOmission n u a w cut =
      Replay.sliceExp (rateWord n u a (growthNum n u a w)) cut (n-w.k-w.x+1) <<<
        (256*recentCount w) := by
  have h : 0 < 128 * den u a := Nat.mul_pos (by decide) (validUnit hu ha).1
  have fit (d : ℕ) : Replay.weights (growthNum n u a w) (128*den u a) d < 2^256 :=
    lt_of_le_of_lt (weights_limit _ _ h (growth_limit hu hn lim) d) (by decide +kernel)
  unfold cachedOmission rateWord
  dsimp only
  rw [Replay.cached_eq _ _ fit,Replay.sliceExp_pack _ (73+1) cut (n-w.k-w.x+1)
    (by omega) (fun i _ => fit i),Replay.sliceExp_pack _ (n+1) cut (n-w.k-w.x+1)
    (by omega) (fun i _ => fit i)]

variable {α : Type} (S : Finset α) (v : α → ℕ) (W : α → Paired.Window) (cut : α → ℕ)

theorem cached_delayed (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (lim : ∀ j ∈ S, recentCount (W j) ≤ n) :
    (∑ j ∈ S, v j * cachedOmission n u a (W j) (cut j)) = delayed S v W cut n u a := by
  rw [←reuse_eq S v W cut hu ha hn lim]
  refine sum_congr rfl fun j hj => ?_
  rw [cachedOmission_eq hu ha hn (lim j hj)]

#print axioms cached_delayed

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
