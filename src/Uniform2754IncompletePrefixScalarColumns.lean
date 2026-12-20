import Uniform2754IncompletePrefixOutlineTotal
import Uniform2754IncompletePrefixColumnProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def Stored (j : Fin 44) (k : Fin 3) (hn : 0 < q) (M : ℕ → ℚ≥0) :=
  ∀ m ≤ q, avg (fun x : Ticket => Stopped.moment (Stopped.family k x hn j.isLt) m) ≤ (M m : ℚ)

theorem Stored.bound {hn : 0 < q} {M : ℕ → ℚ≥0} (h : Stored j k hn M) :
    ∀ m ≤ q, (allRows j k hn).moment m ≤ M m := by
  intro m hm
  rw [allMoment]
  exact h m hm

theorem scalarColumns (hn : 0 < q) (early : j.val < 34)
    (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p) (stored : Stored j k hn M)
    (s : Finset Spot) (b : Outline → ℚ)
    (cap : ∀ d : ↥(catalog j k L q), ∃ B : Fin q → ℚ, (∀ i, 0 ≤ B i) ∧
      (∀ i ∈ (plain d).old, ∑ z ∈ s, flat d i z ≤ B i) ∧
      (1/2:ℚ)^(plan d).pattern.bits * ((plain d).old.map fun i => (p:ℚ)+B i).prod ≤
        b (outline (plan d))) :
    grouped (fun d : ↥(catalog j k L q) => columns (flat d) s) ≤
      2 * (premium M q s.card p : ℚ) * ∑ o ∈ outlines j k L q, b o := by
  rw [mul_sum]
  refine outlineTotal hn early _ (fun d => flatColumnNN d s) _ ?_
  intro d
  obtain ⟨B,nn,le,top⟩ := cap d
  have lim := columnProduct _ M p hp stored.bound d s s.card le_rfl B nn le
  rw [Nat.sub_self,pow_zero,mul_one] at lim
  have cost := mul_le_mul_of_nonneg_left top (show 0 ≤ 2 * (premium M q s.card p : ℚ) by positivity)
  simp only [factor,outline]
  refine (mul_le_mul_of_nonneg_left lim (by positivity)).trans (le_trans ?_ cost)
  exact le_of_eq (by ring)

#print axioms scalarColumns
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
