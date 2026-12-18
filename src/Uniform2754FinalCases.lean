import Uniform2754FinalOuter
import Uniform2754DrawPrice
namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def scaled := Draw2754.acceptance*2^127
theorem scaled_pos : 0 < scaled := by decide +kernel

def Clean := ∃ u : Key, u.m = Search.bare ∧ average u Weak.Nmax ≤ 1/2/scaled

theorem tilted (a : Wide.SetData) (base : Clean) {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Wide.mean a n ≤ Weak.ratio^94 * (1/2/scaled) + Weak.tail := by
  obtain ⟨u,clean,h⟩ := base
  exact ((Wide.monotoneMean a hn).trans (Wide.compare a u clean _ le_rfl)).trans (add_le_add
    (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans Weak.ratioOne) _)) le_rfl)

theorem weak_price (a : Wide.SetData) (base : Clean) {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Alt131.c + Draw2754.acceptance * Wide.mean a n ≤ 28650/10000/2^127 := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tilted a base hn)
    (by decide +kernel : 0 ≤ Draw2754.acceptance))).trans ?_
  decide +kernel

theorem floor_allowance (q : ℕ) : (q:ℚ)*(99/100/2^127) ≤ allowanceAt q := by
  unfold allowanceAt
  split
  · exact (ceilingIff _ _).mpr (loadShort q (by assumption))
  · exact le_rfl

theorem weak_total (a : Wide.SetData) (base : Clean) {n q : ℕ} (hn : n ≤ Weak.Nmax)
    {early retry : ℚ} (he : early ≤ q*(1/10/2^127)) (hr : retry ≤ allowanceAt q/1000) :
    q*(Alt131.c + Draw2754.acceptance * Wide.mean a n) + early + retry ≤ 3 * allowanceAt q := by
  linarith only [mul_le_mul_of_nonneg_left (weak_price a base hn) (Nat.cast_nonneg (α:=ℚ) q),
    floor_allowance q,he,hr]
variable {K : Type} [Fintype K] (ν : Law K) (keys : K → Key) (q : ℕ)
theorem short_price (hq : 1 ≤ q) (hu : q ≤ 380688)
    (h : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/scaled) :
    q * Alt131.c + 20 * Sm.avg ν keys (q+8)+1/2^344 ≤ allowanceAt q := by
  have t : ((2^40+1024:ℕ):ℚ) * Sm.avg ν keys (q+8) ≤
      ((q+8:ℕ):ℚ) * 16 * Sm.avg ν keys (2^40+1024) := by
    rw [Sm.avg,Sm.avg,←RootGame.mul,←RootGame.mul]
    exact RootGame.mono ν fun k => folded (keys k) _ _ (by omega) (by omega)
  refine le_trans (b:=(q:ℚ)*(99/100/2^127)) ?_ ?_
  · have s := scaled_pos
    have m : (q:ℚ)+8 ≤ 9*q := by
      have b : (1:ℚ) ≤ q := by exact_mod_cast hq
      linarith
    change Sm.avg ν keys (2^40+1024) ≤ 1/2/scaled at h
    have v : (2^40+1024:ℚ) * Sm.avg ν keys (q+8) ≤ 9*q*16*(1/2/scaled) := by
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at t
      exact t.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by norm_num)) (by positivity)))
    have k : Alt131.c + 20*(9*16*(1/2/scaled)/(2^40+1024))+1/2^344 ≤ (99/100/2^127 : ℚ) :=
      by decide +kernel
    have m' : (1:ℚ) ≤ q := by exact_mod_cast hq
    linarith only [v,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg q),m']
  · exact floor_allowance q
#print axioms weak_total
#print axioms short_price
end
end Short2755.Primary.RootGame.Alias29.External.Final2754
