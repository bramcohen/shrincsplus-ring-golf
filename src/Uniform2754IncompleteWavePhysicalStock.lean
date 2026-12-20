import Uniform2754IncompleteWaveSupply
import Uniform2754IncompleteWaveLayout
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
theorem physicalStock (small : n ≤ 28) (lo : 29 ≤ t) (up : t ≤ 36)
    (j : Joined p (46-t) t f.site) (miss : ¬Visited p t f.site)
    (inner : Bool) (i b : ℕ) (early : inner = true → t ≤ 35) (hi : inner = true → i < 4)
    (A : Finset (Fin n)) (used : Aᶜ.card ≤ b)
    (fit : Fits n) (k : Finset (Fin n) → ℚ≥0)
    (limit : ∀ a ∉ A, let h := depthAt inner t
      widthAt h (levelOf f p t inner h a) ≤ stretch h * 2^i)
    (absent : ∀ a ∈ A, ∀ r ≤ inner.toNat,
      ¬present f p t inner (depthAt inner t) r inner.toNat a)
    (test : let z := slotShape inner i t b
      ∀ d, 2+inner.toNat ≤ d → d ≤ z.1 →
        ∀ X ⊆ poolAt (levelOf f p t inner (depthAt inner t)) A d,
          fit (.band i inner d (bandWeight inner i z.1 z.2.2 d) X.card) X)
    (next : ∀ X ⊆ A, (∀ a ∈ X, levelOf f p t inner (depthAt inner t) a ≤
      (slotShape inner i t b).1) → 1 ≤ k X) :
    Stocked capacity28 inner i t 28 b fit A k := by
  let z := slotShape inner i t b
  let v := levelOf f p t inner (depthAt inner t)
  have low (a : Fin n) (m : a ∈ A) : 2+inner.toNat ≤ v a :=
    (levelCases (f:=f) (p:=p) (t:=t) (depthTime inner t) a).resolve_left
      (by rintro ⟨r,h,u⟩; exact absent a m r h u)
  refine ⟨stockOf v A inner i z.1 z.2.2,stockLayout _ _ _ _ _ _ (lastLe ..),?_,?_,?_⟩
  · exact (bucketNames ..).trans ((card_le_univ _).trans (by simpa using small))
  · rw [stockWidth _ _ _ _ _ _ low]
    exact areaNeed small lo up j miss inner i b early hi A used limit
  rw [show (if inner then 3 else 2) = 2+inner.toNat by cases inner <;> rfl]
  apply supply v A _ _ _ fit i inner A k (fun _ m _ => m)
  · intro d l u
    apply test d l
    change d ≤ z.1
    omega
  intro X sub hX
  refine next X sub fun a m => ?_
  have q := hX a m
  change v a ≤ z.1
  omega

#print axioms physicalStock
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
