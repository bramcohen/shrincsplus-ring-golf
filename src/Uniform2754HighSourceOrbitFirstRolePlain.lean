import Uniform2754HighSourceOrbitFirstWeights
import Uniform2754HighSourceOrbitFirstFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def discount (B t : ℕ) : ℚ := 2^(B-(t+11))

theorem feeBound (t B l : ℕ) (bits : List Bool) :
    fee t (B+l) bits ≤ base t B / 2^bits.length := by
  unfold fee base
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
    (by positivity)

theorem extraGlobal (t B l j : ℕ) :
    extra t (B+l) j * discount B t ≤ (2:ℚ)^j-1 :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
    (extraNN _ _ _)) (extraPaid _ _ _)

def plain (t B : ℕ) (S : Finset (Fin n)) (V : ℕ → Fin n → ℚ) :=
    1 + ∑ U∈pairs S,(∏ i∈U,V U.card i)/discount B t ^ (U.card-1)

theorem simple {S : Finset (Fin n)} {B : ℕ} {l j : Fin n → ℕ}
    (V : ℕ → Fin n → ℚ) (nn : ∀ r i,0 ≤ V r i)
    (gain : ∀ U∈pairs S, ∀ i∈U,((2:ℚ)^j i-1)^(U.card-1) ≤ (V U.card i)^U.card)
    {a : Fin n} (ha : a∈S) (mx : ∀ i∈S,extra t (B+l i) (j i) ≤ extra t (B+l a) (j a)) :
    (∏ i∈S.erase a,excess t (B+l i) (j i)) ≤ plain t B S V := by
  have pos : 0 < discount B t := by unfold discount;positivity
  have e (i : Fin n) : excess t (B+l i) (j i) = 1+extra t (B+l i) (j i) := by unfold extra;ring
  simp_rw [e]
  unfold plain
  refine noSingle (fun i => extraNN t (B+l i) (j i)) ha mx _
    (fun _ _ => div_nonneg (prod_nonneg fun i _ => nn _ i) (by positivity)) ?_
  intro U u
  let z := U.card-1
  have p (i : Fin n) (m : i∈U) :
      (extra t (B+l i) (j i))^z * (discount B t)^z ≤ (V U.card i)^U.card := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (extraNN _ _ _) pos.le)
        (extraGlobal t B (l i) (j i)) z).trans (gain U u i m)
  have d := prod_le_prod (fun i _ => mul_nonneg (pow_nonneg (extraNN t (B+l i) (j i)) z)
    (pow_nonneg pos.le z)) p
  rw [prod_mul_distrib,prod_const,prod_pow,prod_pow] at d
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact d

def flat (r j : ℕ) : ℚ := 2^j-1

theorem flatOk (j r : ℕ) (high : 2≤r) : ((2:ℚ)^j-1)^(r-1) ≤ flat r j ^ r := by
  unfold flat
  cases j with
  | zero => rw [pow_zero,sub_self,zero_pow (by omega : r-1≠0),zero_pow (by omega : r≠0)]
  | succ j =>
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 1≤j+1 by omega)
    rw [pow_one] at h
    exact pow_le_pow_right₀ (by linarith) (by omega)
#print axioms simple
#print axioms flatOk
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
