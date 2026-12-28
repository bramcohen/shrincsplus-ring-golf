import LateDirectBranch
import Uniform2754ChainLateProofSatRowCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
noncomputable section
set_option maxHeartbeats 2400000

variable {u b n : ℕ}

private theorem stepScalePos {u : ℕ} (hu : Width u) (b n : ℕ) : 0 < Packed.scale u b n 1 := by
  have h := (Paths.limits b).1
  have d := Packed.denPos hu b
  unfold Packed.scale denominator
  positivity

private theorem shortRates (u b n age : ℕ) (w : Window)
    (hw : w.k + w.x + w.y + w.z ≤ n) : (rates u b n age w).length ≤ n := by
  have size (a t m : ℕ) : (Packed.cohort (den u b) a t m).length = m := by
    cases m <;> simp [Packed.cohort]
  unfold rates
  split_ifs <;> simp only [Packed.detail, List.length_append, List.length_replicate, size] <;> omega

theorem low_le_sixteen (hu : Width u) (hb : 2 ≤ b) (A : Deck) (Q : Page)
    (i : Bool) (age : ℕ) (w : Window) (hw : w.k + w.x + w.y + w.z ≤ n) :
    (low u b n A Q i age w : ℚ) / Packed.scale u b n 1 ≤
    (low 16 b n A Q i age w : ℚ) / Packed.scale 16 b n 1 := by
  unfold low
  rw [← leftCut, ← leftCut]
  exact branchBelow16 hu (shortRates _ _ _ _ _ hw) (shortRates _ _ _ _ _ hw)
    (ratesBelow16 hu hb n age w) _

theorem high_le_sixteen (hu : Width u) (hb : 2 ≤ b) (n : ℕ) (A : Deck) (Q : Page)
    (i : Bool) (k c : ℕ) :
    (high u b n A Q i k c : ℚ) / Packed.scale u b n 1 ≤
    (high 16 b n A Q i k c : ℚ) / Packed.scale 16 b n 1 := by
  have len (v : ℕ) : (Packed.pool v b n k (n-k)).length ≤ n := by
    simp only [Packed.pool, List.length_append, List.length_replicate]
    omega
  unfold high
  rw [← Larger.poolRowsEq, ← Larger.poolRowsEq]
  unfold Larger.fallback
  exact branchBelow16 hu (len _) (len _) (poolBelow16 hu hb n k (n-k)) _

private theorem upward_le_of_ratio {x y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : (x : ℚ) / d ≤ (y : ℚ) / e) : Packed.upward x d ≤ Packed.upward y e := by
  have z : y ≤ Packed.upward y e * e := (ceilLE he).mp le_rfl
  have t : (y : ℚ) / e ≤ (Packed.upward y e : ℚ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < e)).mpr
    exact_mod_cast z
  apply (ceilLE hd).mpr
  have h' := (div_le_iff₀ (by positivity : (0 : ℚ) < d)).mp (h.trans t)
  exact_mod_cast h'

private theorem roundUp_mono (n : ℕ) {x y : ℕ} (h : x ≤ y) : roundUp n x ≤ roundUp n y := by
  unfold roundUp Packed.upward
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.add_le_add_right h _))

theorem advance_fine_le_sixteen (hu : Width u) (hb : 2 ≤ b) (A : Deck) (I Q : Page)
    (i : Bool) (age : ℕ) (w : Window) (hw : w.k + w.x + w.y + w.z ≤ n) :
    (advance u b n A I Q).fine i age w ≤ (advance 16 b n A I Q).fine i age w := by
  simp only [advance]
  apply roundUp_mono
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  apply upward_le_of_ratio (stepScalePos hu ..) (stepScalePos (Or.inl rfl) ..)
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact add_le_add (low_le_sixteen hu hb A Q i age w hw) (high_le_sixteen hu hb n A Q i _ _)

theorem advance_pool_le_sixteen (hu : Width u) (hb : 2 ≤ b) (n : ℕ) (A : Deck)
    (I Q : Page) (i : Bool) (k : ℕ) :
    (advance u b n A I Q).pool i k ≤ (advance 16 b n A I Q).pool i k := by
  simp only [advance]
  apply roundUp_mono
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  exact upward_le_of_ratio (stepScalePos hu ..) (stepScalePos (Or.inl rfl) ..)
    (high_le_sixteen hu hb n A Q i k 0)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
