import Uniform2754BlockFoldGeneric
import Uniform2754ChainScalarProofWindow
import Uniform2754ChainBinsConvolve
import Uniform2754ChainPrefixProofShift
import Uniform2754SmallDueWindow

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Uniform2754.ChainScalarProof
open Finset

def cappedRun (R : Rates) (f : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, k => f k
  | d+1, n, k => ∑ j ∈ range (11-n), run R (cappedRun R f d (k+j)) k j
def tower (G : Kernel) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => f
  | d+1 => next G (tower G f d)

theorem cap_transfer {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G)
    (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) (d : ℕ) :
    (∀ i, 0 ≤ tower G f d i) ∧
    ∀ n k, k ≤ n → cappedRun R f d n k ≤ tower G f d k := by
  induction d with
  | zero => exact ⟨nn, fun _ _ _ => le_rfl⟩
  | succ d ih =>
    refine ⟨nextNN G _ ih.1, ?_⟩
    intro n k hk
    rw [cappedRun, tower]
    exact transfer a q k n hk (fun j => cappedRun R f d (k+j)) (tower G f d)
      ih.1 (fun j _ i hi => ih.2 (k+j) i hi)

theorem two_steps (R : Rates) :
    window R = ∑ k ∈ range 11, eg x k * cappedRun R guard 2 k k := by
  simp only [window, cappedRun]

theorem window_tower {R : Rates} {G : Kernel} (a : Upper R) (q : Quoted R G) :
    window R ≤ ∑ k ∈ range 11, eg x k * tower G guard 2 k := by
  rw [two_steps]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    ((cap_transfer a q guard guardNN 2).2 k k le_rfl) (egNN k)

#print axioms cap_transfer
#print axioms two_steps
#print axioms window_tower
end Uniform2754.ChainScalarProof

namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open _root_.Uniform2754.BlockFold

def binRow (p : ℚ × ℚ) (f : ℕ → ℚ) (i : ℕ) := p.1*f i+p.2*f (i+1)

private theorem bin_append (xs ys : List (ℚ × ℚ)) (f : ℕ → ℚ) :
    foldVal binRow (xs ++ ys) f = foldVal binRow ys (foldVal binRow xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (binRow x f)

private theorem bin_replicate (a b : ℚ) (k : ℕ) (f : ℕ → ℚ) :
    foldVal binRow (List.replicate k (a,b)) f = conv a b k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', bin_append, ih]
    rfl

theorem bins_fold (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) :
    mix a b c d k m f = _root_.Uniform2754.BlockFold.foldVal binRow
      (List.replicate m (c,d) ++ List.replicate k (a,b)) f := by
  rw [bin_append, bin_replicate, bin_replicate]
  rfl

theorem bins_swap (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) :
    mix a b c d k m f = mix c d a b m k f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    rw [addSecond, ih]
    rfl

#print axioms bin_append
#print axioms bin_replicate
#print axioms bins_fold
#print axioms bins_swap
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed

theorem prefix_full (w : Window) (n a i t : ℕ) :
    move w n a i t = Paired.Duty.fullStep w n a i t := rfl

#print axioms prefix_full
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed
end
