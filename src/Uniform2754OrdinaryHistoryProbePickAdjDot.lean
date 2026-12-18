import Uniform2754OrdinaryHistoryProbePickNetGrouped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

def coeff : List (ℚ × ℚ) → ℕ → ℚ
  | [],i => if i=0 then 1 else 0
  | a::L,i => a.1 * coeff L i + if i=0 then 0 else a.2 * coeff L (i-1)

theorem vanished (L : List (ℚ × ℚ)) (i : ℕ) (large : L.length < i) : coeff L i = 0 := by
  induction L generalizing i with
  | nil => simp [coeff,show i ≠ 0 by simpa using large.ne']
  | cons a L ih =>
    rw [List.length_cons] at large
    rw [coeff,if_neg (by omega : i≠0),ih _ (by omega),ih _ (by omega)]
    ring

def dot (n : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) (j : ℕ) :=
  ∑ i ∈ range (n+1),p i * f (j+i)

theorem mixDot (L : List (ℚ × ℚ)) (f : ℕ → ℚ) (j : ℕ) :
    mix L f j = dot L.length (coeff L) f j := by
  induction L generalizing j with
  | nil => simp [mix,dot,coeff]
  | cons a L ih =>
    rw [mix,ih,ih,List.length_cons]
    unfold dot
    simp only [coeff,add_mul,sum_add_distrib]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [vanished L (L.length+1) (by omega),mul_zero,zero_mul,add_zero,mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    conv_rhs => rw [sum_range_succ']
    rw [if_pos rfl,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,mul_assoc]
    rw [show j+1+i=j+(i+1) by omega]

#print axioms mixDot
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
