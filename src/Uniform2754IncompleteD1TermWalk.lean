import Uniform2754IncompleteD1SixLengths
import Uniform2754IncompleteD1PackedParts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

set_option exponentiation.threshold 4096
open _root_.Uniform2754.D1 (Item)

namespace Schedule
variable (s : Schedule) (book : hasPrices) (M : ℕ → ℚ≥0)
variable {q t m L c : ℕ} (hi : q ≤ 28)

theorem pricedPiece {a : Item} (mem : a ∈ _root_.Uniform2754.D1.prices)
    (fit : applies m L (Secondary.height t L) c a)
    (u v : ℕ) (quote : (a.amount:ℚ≥0) / (2^a.bits)^2 * 2^156 ≤ u)
    (marker : (s.bill book M q t m hi).marker M L c * 2^96 ≤ v) :
    (s.bill book M q t m hi).piece M L c * 2^252 ≤
      premium M q c ((a.price:ℚ≥0)/1000) * u * v := by
  rw [Bill.piece]
  split
  · have h := s.ceiling book hi (M:=M) (N:=M) (fun _ _ => le_rfl) t m L c mem fit
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h zero_le) zero_le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (mul_le_mul_of_nonneg_left quote zero_le) marker zero_le zero_le)
    unfold cost
    rw [show (252:ℕ) = 156 + 96 by decide,pow_add]
    ac_rfl
  · rw [zero_mul]
    exact zero_le

def Walk (p : Bill t q m) (M : ℕ → ℚ≥0) (c : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, n, _ => n = 0
  | x+1, n, w =>
    (p.piece M (x+1) c = 0 ∧ Walk p M c x n w) ∨
    (0 < n ∧ 5 ≤ w%16 ∧ w%16 ≤ 9 ∧
      p.piece M (x+1) c * 2^252 ≤ premium M q c (((w%16:ℕ):ℚ≥0)/1000) *
        ((w/16%2^192:ℕ):ℚ≥0) * ((w/2^196%2^224:ℕ):ℚ≥0) ∧
      Walk p M c x (n-1) (w/2^420))

theorem Walk.terms {p : Bill t q m} {M : ℕ → ℚ≥0} {x n w : ℕ}
    (h : Walk p M c x n w) :
    _root_.Uniform2754.D1.Packed.Terms M q c n w
      ((∑ j ∈ range x, p.piece M (j+1) c) * 2^252) := by
  induction x generalizing n w with
  | zero =>
    rw [Walk] at h
    rw [h,sum_range_zero,zero_mul]
    exact .nil _
  | succ x ih =>
    rw [Walk] at h
    rw [sum_range_succ,add_comm,add_mul]
    rcases h with ⟨e,tail⟩ | ⟨pos,lo,top,pay,tail⟩
    · rw [e,zero_mul,zero_add]
      exact ih tail
    · cases n with
      | zero => omega
      | succ n => exact .cons lo top pay (ih tail)

theorem countTerms {n w : ℕ} (le : c ≤ q)
    (walk : Walk (s.bill book M q t m hi) M c (min (gapLimit q (t+11)) 6) n w) :
    _root_.Uniform2754.D1.Packed.Terms M q c n w
      ((s.bill book M q t m hi).byCount M c * 2^252) := by
  rw [s.sixLengths book M hi le]
  exact walk.terms

#print axioms countTerms
#print axioms Walk.terms
#print axioms pricedPiece
end Schedule
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
