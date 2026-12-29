import Uniform2752ReaderSourceAtoms

/-! A single installed law including the key gives all fixed-key
installed laws. Key recovery applies pointwise before the exchange. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {I J A B : Type} [Fintype J] [Nonempty J] [Fintype I]
    [Nonempty I] [DecidableEq B]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (z : ∀ i j, L (i,j) → B)

def jointSample : ProbComp B := uniform J >>= fun j => sampleAt L z j

theorem joint_atom_law (t : B) :
    Pr[= t | jointSample L z] =
      ENNReal.ofReal (umean J (fun j => massAt L z j t) : ℝ) := by
  have nn (j : J) : 0 ≤ massAt L z j t :=
    umean_nonneg fun _ => umean_nonneg fun _ => by split <;> simp
  rw [← atom_mean, jointSample, expectedValue_bind, ← uniformMean _ nn]
  exact congrArg (expectedValue (uniform J)) (funext fun j =>
    sampleAt_mean L z j (fun b => if b = t then 1 else 0) (fun _ => by split <;> simp))

omit [DecidableEq B] in
private theorem split_key (p : J → ProbComp B) (key : B → J)
    (respects : ∀ j t, key t ≠ j → Pr[= t | p j] = 0) (t : B) :
    Pr[= t | uniform J >>= p] = (Fintype.card J : ℝ≥0∞)⁻¹ * Pr[= t | p (key t)] := by
  rw [probOutput_bind_eq_tsum, tsum_eq_single (key t)]
  · rw [uniform, @probOutput_uniformSample J (SampleableType.ofFintype J)]
  · intro j hj
    rw [respects j t (Ne.symm hj), mul_zero]

theorem key_slice (key : B → J) (install : J → A → B) (p : ProbComp A)
    (givenKey : ∀ i j c, key (z i j c) = j)
    (putKey : ∀ j a, key (install j a) = j)
    (joint : ∀ t, Pr[= t | uniform J >>= fun j => install j <$> p] =
      ENNReal.ofReal (umean J (fun j => massAt L z j t) : ℝ)) (j : J) (t : B) :
    Pr[= t | install j <$> p] = ENNReal.ofReal (massAt L z j t : ℝ) := by
  have miss (k : J) (b : B) (ne : key b ≠ k) : Pr[= b | install k <$> p] = 0 := by
    have nx (a : A) : b ≠ install k a := fun h => ne (h.symm ▸ putKey k a)
    simp only [probOutput_map_eq_tsum_ite, nx, if_false, tsum_zero]
  have off (k : J) (b : B) (ne : key b ≠ k) : Pr[= b | sampleAt L z k] = 0 := by
    have nx (i c) : b ≠ z i k c := fun h => ne (h.symm ▸ givenKey i k c)
    simp only [sampleAt, probOutput_bind_eq_tsum, probOutput_map_eq_tsum_ite, nx, if_false, tsum_zero, mul_zero]
  have eq := (joint t).trans (joint_atom_law L z t).symm
  rw [split_key (fun k => install k <$> p) key miss, jointSample,
    split_key (sampleAt L z) key off] at eq
  have atom : Pr[= t | sampleAt L z j] = ENNReal.ofReal (massAt L z j t : ℝ) := by
    rw [← atom_mean]
    exact sampleAt_mean L z j (fun b => if b = t then 1 else 0) (fun _ => by split <;> simp)
  rw [← atom]
  by_cases ht : key t = j
  · subst j
    have pos : (Fintype.card J : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h := congrArg (fun w => (Fintype.card J : ℝ≥0∞) * w) eq
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel pos (ENNReal.natCast_ne_top _), one_mul] using h
  · rw [miss j t ht, off j t ht]

end
end Uniform2752.Machine.Completion
