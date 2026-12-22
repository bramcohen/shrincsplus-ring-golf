import Uniform2753ProfilePage
import Uniform2753TableStart

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}

variable {k : Fin 3} {p : Fin 44} {Y : Pay}
namespace PacketCounts

open Packed
open Mixed.Combine
theorem profileStart (hu : Width u) (b : Fin 11) (c : ℕ)
    (hb : 2 ≤ b.val) (hc : c < 4) (hn : n ≤ 28)
    (j r : ℕ) (v : ℚ) (hv : 0 < v) (D : ℕ) (hd : 0 < D)
    (C : Mixed.Coarse.Cuts) (T : Prices) (mono : IsMonotone T n)
    (rate : Census.Group → ℕ)
    (eight : ∀ y, 8 ≤ rate y → y.1 < 3 ∧ y.2 ≠ 1)
    (four : ∀ y, 4 ≤ rate y → (y.1 < 3 ∨ (j=32 ∧ y.1=3)) ∧ y.2 ≠ 1)
    (two : ∀ y, 2 ≤ rate y → y.1 ≠ 4)
    (major : Majorant n b k j r rate (fun h m a => (T h m a : ℚ) / D / v)) :
    Mixed.Combine.initial u b (Native.last (n:=n) b c u
      (fun f => Census.packetQuote k j (Census.grouped b.val false) f r)) ≤
      ((rootCharge u n b C (page b n u (library 28 b c) (finePage n j T) (poolPage n j T)) : ℚ) /
        ((u:ℚ)^n * Packed.scale u b.val n D)) / v := by
  apply tableStart hu b c hb hc hn D hd C (finePage n j T) (poolPage n j T) _ v hv
  · intro w z hz _
    apply profileDominates j r hv.le rate _ eight four two major
    intro m a s
    dsimp only
    rw [mul_div_cancel₀ _ hv.ne']
    exact poolLe j D T mono w z hz m a s
  intro w _
  apply profileDominates j r hv.le rate _ eight four two major
  intro m a s
  dsimp only
  rw [mul_div_cancel₀ _ hv.ne',fineEq]
#print axioms profileStart
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
