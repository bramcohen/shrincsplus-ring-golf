import Uniform2754IncompleteWaveBuckets
import Uniform2754IncompleteWaveArea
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
open _root_.Uniform2754.IncompleteSlots (classes)
open _root_.Uniform2754.IncompleteSlots.Policy (width)

def stockOf (v : Fin n → ℕ) (A : Finset (Fin n)) (inner : Bool) (i J : ℕ) (tail : ℤ) :=
  buckets v A (bandWeight inner i J tail) (2+inner.toNat) (J+1-(2+inner.toNat))

theorem stockLayout (v : Fin n → ℕ) (A : Finset (Fin n)) (inner : Bool)
    (i J : ℕ) (tail : ℤ) (last : J ≤ 8) :
    (stockOf v A inner i J tail).map Prod.fst = classes inner i J tail := by
  cases inner <;> interval_cases J <;> rfl

theorem stockWidth (v : Fin n → ℕ) (A : Finset (Fin n)) (inner : Bool)
    (i J : ℕ) (tail : ℤ) (low : ∀ a ∈ A, 2+inner.toNat ≤ v a) :
    width (stockOf v A inner i J tail) = ∑ a ∈ A, net J (v a) := by
  unfold width stockOf
  rw [bucketSum v A _ _ _ (fun w => w.w)]
  apply sum_congr rfl
  intro a ha
  have u := low a ha
  unfold net bandWeight grantEach
  split_ifs <;> first | rfl | omega

#print axioms stockLayout
#print axioms stockWidth
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
