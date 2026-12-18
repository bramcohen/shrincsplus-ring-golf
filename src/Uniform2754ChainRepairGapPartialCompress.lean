import Uniform2754ChainRepairGapPartialMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n : ℕ} {g : Fin n → Status}

def compressed (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) :=
  ∑ p : Pick (Fin n), weight g u b.val p *
    ∑ d : Mask,Masks.ind (fits c d) *
      innerMenu b c u (atAge b.val g 0).card f d (needMask e d) (V g) p

theorem compressShort (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (h : Limit4 b.val g) :
    menuFee b c u f V e g = compressed b c u f V e g := by
  rw [withoutRanks,compressed,Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have t := congrArg (fun v => Masks.ind (fits c d)*v)
    (digitMatrix b c u f d (needMask e d) (V g) h.1)
  simp only [mul_sum] at t
  refine t.trans ?_
  exact sum_congr rfl fun _ _ => mul_left_comm ..

open Cut
theorem compressedCost {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}
    {V : (Fin n → Status) → ℕ → ℚ}
    (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (Q : Quotes (Fin n))
    (last : ∀ i j g,Limit4 b.val g →
      avg (fun f => compressed b c (Event.width k) (stencil b.val f) V i g) ≤ Q b.val i j g)
    (step : ∀ a,a<b.val → ∀ i j g, Limit4 a g →
      avg (fun f => linear (Event.width k) a f mark4 (Q (a+1)) i j g) ≤ Q a i j g) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  refine finiteCost hn hc hp nn pay Q ?_ step
  intro i j g p
  simp_rw [fun f => compressShort b c (Event.width k) (stencil b.val f) V i p]
  exact last i j g p
#print axioms compressedCost
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
