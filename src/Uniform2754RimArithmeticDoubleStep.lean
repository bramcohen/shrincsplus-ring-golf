import Uniform2754RimArithmeticDoubleBlock
import Uniform2754RimArithmeticOne
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 1200000

theorem side_congr (K F K' F' : Matrix) (A : ℕ) (U V U' V' : Curve) (c : ℕ)
    (hk : ∀ i, K c i = K' c i) (hf : ∀ i, F c i = F' c i)
    (hu : ∀ i ≤ c+1, U i = U' i) (hv : ∀ i ≤ c, V i = V' i) :
    sideStep K F A U V c = sideStep K' F' A U' V' c := by
  unfold sideStep
  exact congrArg₂ (· + ·) (dot_congr _ _ _ _ _ hk (by intro i hi; rw [hu i (by omega),hv i hi]))
    (dot_congr _ _ _ _ _ hf hu)

theorem two_congr (K F G D K' F' G' D' E : Matrix) (A : ℕ)
    (U V W L R U' V' W' L' R' : Curve) (c : ℕ)
    (hk : ∀ i, K c i = K' c i) (hf : ∀ i, F c i = F' c i)
    (hg : ∀ i, G c i = G' c i) (hd : ∀ i, D c i = D' c i)
    (hu : ∀ i ≤ c+2, U i = U' i) (hv : ∀ i ≤ c+1, V i = V' i)
    (hw : ∀ i ≤ c, W i = W' i) (hl : ∀ i ≤ c, L i = L' i) (hr : ∀ i ≤ c, R i = R' i) :
    twoStep K F G D E A U V W L R c = twoStep K' F' G' D' E A U' V' W' L' R' c := by
  unfold twoStep
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    (congrArg₂ (· + ·) ?_ ?_)
  · apply dot_congr _ _ _ _ _ hk
    intro i hi
    unfold zeroTerm
    rw [hu i (by omega),hv i (by omega),hw i hi]
  · apply dot_congr _ _ _ _ _ hf
    intro i hi
    unfold firstTerm
    rw [hu i (by omega),hv i hi]
  · exact dot_congr _ _ _ _ _ hg hu
  · apply dot_congr _ _ _ _ _ (fun _ => rfl)
    intro i hi
    rw [hl i hi,hr i hi,hv i (by omega)]
  · apply dot_congr _ _ _ _ _ hd
    intro i hi
    rw [hu i (by omega)]

theorem later_zero (z : Cut) (c : ℕ) : later z c 0 = centerStep centerGuard c :=
  center_block [5,4,3,2] rfl 56 guards centerGuard guards_center z c

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
