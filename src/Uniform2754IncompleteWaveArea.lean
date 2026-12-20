import Uniform2754IncompleteWaveNeed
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
def depthAt (inner : Bool) (t : ℕ) := if inner then 10 else if t ≤ 34 then 11 else 10

theorem depthTime (inner : Bool) (t : ℕ) : horizon inner (depthAt inner t) := by
  cases inner <;> simp [horizon,depthAt]
  omega

theorem areaLe (small : n ≤ 28) (lo : 29 ≤ t) (up : t ≤ 36)
    (j : Joined p (46-t) t f.site) (miss : ¬Visited p t f.site)
    (inner : Bool) (early : inner = true → t ≤ 35) :
    let h := depthAt inner t
    stretch h * (spanUnits inner - allowanceAt inner t) ≤
      ∑ a, widthAt h (levelOf f p t inner h a) := by
  intro h
  refine le_trans ?_ (occupiedLe (p:=p) (f:=f) (t:=t) (depthTime inner t))
  cases inner
  · have bound := outerWindow small lo up j miss
    by_cases ht : t ≤ 34
    · rw [if_pos ht] at bound
      simp only [h,depthAt,ht,↓reduceIte,Bool.false_eq_true]
      exact bound
    rw [if_neg ht] at bound
    simp only [h,depthAt,ht,↓reduceIte,Bool.false_eq_true,stretch,spanUnits,
      allowanceAt,leftEdge,zero_mul,mul_one,one_mul,show ¬(10:ℕ) = 11 by decide]
    exact bound
  simpa [h,depthAt,stretch,spanUnits,allowanceAt,leftEdge] using
    innerWindow small lo (early rfl) j miss

theorem areaNeed (small : n ≤ 28) (lo : 29 ≤ t) (up : t ≤ 36)
    (j : Joined p (46-t) t f.site) (miss : ¬Visited p t f.site)
    (inner : Bool) (i b : ℕ) (early : inner = true → t ≤ 35) (hi : inner = true → i < 4)
    (A : Finset (Fin n)) (used : Aᶜ.card ≤ b)
    (limit : ∀ a ∉ A, let h := depthAt inner t
      widthAt h (levelOf f p t inner h a) ≤ stretch h * 2^i) :
    (slotShape inner i t b).2.1 ≤
      (↑(∑ a ∈ A, net (slotShape inner i t b).1 (levelOf f p t inner (depthAt inner t) a)) : ℤ) :=
  needLe inner i t b hi _ A small used limit (areaLe small lo up j miss inner early)

#print axioms areaNeed
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
