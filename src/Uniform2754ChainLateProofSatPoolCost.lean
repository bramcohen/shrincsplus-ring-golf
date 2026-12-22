import Uniform2754ChainLateProofSatSlabRead
import Uniform2754ChainLateProofSatStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Sparse Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2000000

abbrev PoolRates := ℕ → ℕ → Bool → Bool → ℕ → ℕ

def PoolRates.Valid (R : PoolRates) (A : Deck) (n : ℕ) :=
  ∀ k d, k+d ≤ n → ∀ i o s, s ≤ k+d → Blend.combine A 28 k d i o s = R k d i o s

def packedPool (W : ℕ → Bool → Bool → ℕ) : PoolRates :=
  fun k d i o s => _root_.Uniform2754.DirectKernel.slice 544 (29*k+s) (W d i o)

theorem packedPool_valid {L : _root_.Uniform2754.DirectKernel.Lines} {A : Deck} {n : ℕ} {W : ℕ → Bool → Bool → ℕ}
    (hn : n ≤ 28)
    (ok : ∀ d ≤ n, ∀ i o, L.Valid d i o ∧ L.word d i o = W d i o)
    (rates : ∀ k d, k+d ≤ n → ∀ i, Channels.Valid L.rate A k d i) :
    (packedPool W).Valid A n := by
  intro k d h i o s hs
  obtain ⟨fit,w⟩ := ok d (by omega) i o
  rw [packedPool,←w]
  exact fromLines fit (h.trans hn) hs (rates k d h i)

def PoolRates.dot (R : PoolRates) (V : Page) (k d : ℕ) (i : Bool) :=
  Blend.rowSum (fun s =>
    R k d i true s * V.pool true s + R k d i false s * V.pool false s) (k+d+1)

def PoolRates.tail (R : PoolRates) (V : Page) (u b n : ℕ) : Tail :=
  fun i k c => Blend.rowSum (fun d => if c ≤ d then
    Blend.weight u b n k (Packed.pool u b n k (n-k)) d * R.dot V k d i else 0) (n-k+1)

def Page.Full (V : Page) (n : ℕ) := ∀ i, ∀ k ≤ n, V.pool i k ≠ 0

instance (V : Page) (n : ℕ) : Decidable (V.Full n) := by unfold Page.Full; infer_instance

theorem PoolRates.dotLE {R : PoolRates} {A : Deck} {n k d : ℕ} {Q V : Page}
    (ok : R.Valid A n) (v : V.Full n) (h : Covers (unitSize n) Q V)
    (hk : k+d ≤ n) (i : Bool) :
    pooledDot A k d i Q ≤ R.dot V k d i * unitSize n := by
  simp only [dot,sumRow]
  have test := pooledDotLE A k d i Q (unitSize n) V.pool (R k d i)
    (ok k d hk i) (fun o s hs _ => h.2 o s (v o s (hs.trans hk)))
  simpa only [Fintype.sum_bool] using test



theorem PoolRates.tailLE {R : PoolRates} {A : Deck} {n : ℕ} {Q V : Page}
    (ok : R.Valid A n) (v : V.Full n) (h : Covers (unitSize n) Q V)
    (u b : ℕ) (i : Bool) (k : ℕ) (hk : k ≤ n) (c : ℕ) :
    high u b n A Q i k c ≤ R.tail V u b n i k c * unitSize n := by
  rw [tail,sumRow]
  exact highLE u b n A Q i k c hk (fun d => R.dot V k d i)
    (fun d hd _ => dotLE ok v h (by omega) i)

#print axioms PoolRates.tailLE
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
