import Uniform2754ChainWarmProofTraceLagExtract
import Uniform2754ChainWarmProofTraceLagBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)

def offsetAt (N r l p i : ℕ) := i+r*(p+(N+1)*l)

theorem codeSplit {r i j u v : ℕ} (hi : i<r) (hj : j<r) (h : i+r*u = j+r*v) :
    u=v ∧ i=j := by
  have ex (a b c d : ℕ) (ha : a<r) (hb : a+r*b = c+r*d) : d ≤ b := by
    by_contra hn
    have hh := Nat.mul_le_mul_left r (show b+1 ≤ d by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  have e := le_antisymm (ex _ _ _ _ hj h.symm) (ex _ _ _ _ hi h)
  exact ⟨e,by rw [e] at h;omega⟩

theorem codeUnique {N r l p i a b j : ℕ} (hp : p<N+1) (hb : b<N+1)
    (hi : i<r) (hj : j<r) (h : offsetAt N r l p i = offsetAt N r a b j) :
    l=a ∧ p=b ∧ i=j := by
  obtain ⟨h₁,h₂⟩ := codeSplit hi hj h
  exact ⟨(codeSplit hp hb h₁).1,(codeSplit hp hb h₁).2,h₂⟩

def bigPoly (B : WarmCore.Cube) (q d count a h r : ℕ) (R : List (Lag.Point × ℕ)) : ℕ[X] :=
  let N := q-(count+a)
  ∑ l ∈ range (N+1),∑ p ∈ range (N+1),∑ i ∈ range r,
    Polynomial.C (valueAt B q d count p l a h R i) * Polynomial.X ^ offsetAt N r l p i

theorem bundleEq (B : WarmCore.Cube) (q d count a h r b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.bundle B q d count a h R r b = (bigPoly B q d count a h r R).eval b := by
  simp only [blendBundle,blend,fullMix,sum_mul,bigPoly,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,offsetAt,Nat.mul_add,pow_add,pow_mul]
  iterate 3
    apply sum_congr rfl
    intro _ _
  ring

theorem readBundle (B : WarmCore.Cube) (q d count a h r b : ℕ) (R : List (Lag.Point × ℕ))
    (ok : Lag.bundle B q d count a h R r 1 < b)
    (l p i : ℕ) (hl : l < q-(count+a)+1) (hp : p < q-(count+a)+1) (hi : i<r) :
    limb b (Lag.bundle B q d count a h R r b) (offsetAt (q-(count+a)) r l p i) =
      valueAt B q d count p l a h R i := by
  rw [bundleEq] at ok ⊢
  rw [polynomial_limb _ _ ok]
  simp only [bigPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem l (mem_range.mpr hl)]
  · rw [sum_eq_single_of_mem p (mem_range.mpr hp)]
    · rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · simp
      intro j hj hn
      split
      next e =>
        have hj' := mem_range.mp hj
        first | exact False.elim (hn (codeUnique hp hp hj' hi e).2.2)
              | exact False.elim (hn (codeUnique hp hp hi hj' e).2.2.symm)
      rfl
    intro y hy hn
    apply sum_eq_zero
    intro j hj
    split
    next e =>
      first | exact False.elim (hn (codeUnique (mem_range.mp hy) hp (mem_range.mp hj) hi e).2.1)
            | exact False.elim (hn (codeUnique hp (mem_range.mp hy) hi (mem_range.mp hj) e).2.1.symm)
    rfl
  intro z _ hn
  apply sum_eq_zero
  intro y hy
  apply sum_eq_zero
  intro j hj
  split
  next e =>
    first | exact False.elim (hn (codeUnique (mem_range.mp hy) hp (mem_range.mp hj) hi e).1)
          | exact False.elim (hn (codeUnique hp (mem_range.mp hy) hi (mem_range.mp hj) e).1.symm)
  rfl

#print axioms readBundle
