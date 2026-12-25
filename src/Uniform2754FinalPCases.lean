import Uniform2754FinalCases
import Uniform2754DrawPCallsDraw
import Uniform2754DrawPPrice
import Uniform2754FinalPDraw
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open _root_.Uniform2754.Calls.DigestP (acceptance)

theorem acc_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < acceptance P := by
  have c := _root_.Uniform2754.Calls.DigestP.const_fact
  have z := _root_.Uniform2754.Calls.DigestP.Z_pos
  have hk : 0 < P.K := Nat.mul_pos (by norm_num) P.hpos
  unfold _root_.Uniform2754.Calls.DigestP.acceptance
  rw [← Nat.mul_assoc, c]
  exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos z (by positivity)) hk)) (by positivity)

def scaled (P : _root_.Alias29.U2754.DigestP.Point) : ℚ := acceptance P*2^127
theorem scaled_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < scaled P :=
  mul_pos (acc_pos P) (by positivity)

structure ShortWeak (P : _root_.Alias29.U2754.DigestP.Point) (d B : ℚ) : Prop where
  hd : d ≥ 380688 * acceptance P
  S : Alt131.c + (d+16)*(9*16*(1/2/scaled P)/(2^40+1024)) + 1/2^344 ≤ (99/100/2^127 : ℚ)
  W : Alt131.c + acceptance P * (Weak.ratio^94 * (1/2/scaled P) + Weak.tail) ≤ B/2^127
  hB : B + 1/10 ≤ 99/100*(2999/1000)

def Clean (P : _root_.Alias29.U2754.DigestP.Point) :=
  ∃ u : Key, u.m = Search.bare ∧ average u Weak.Nmax ≤ 1/2/scaled P

theorem tilted (P : _root_.Alias29.U2754.DigestP.Point) (a : Wide.SetData) (base : Clean P)
    {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Wide.mean a n ≤ Weak.ratio^94 * (1/2/scaled P) + Weak.tail := by
  obtain ⟨u,clean,h⟩ := base
  exact ((Wide.monotoneMean a hn).trans (Wide.compare a u clean _ le_rfl)).trans (add_le_add
    (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans Weak.ratioOne) _)) le_rfl)

theorem weak_price (P : _root_.Alias29.U2754.DigestP.Point) {d B : ℚ} (F : ShortWeak P d B)
    (a : Wide.SetData) (base : Clean P) {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Alt131.c + acceptance P * Wide.mean a n ≤ B/2^127 :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tilted P a base hn) (acc_pos P).le)).trans F.W

theorem weak_total (P : _root_.Alias29.U2754.DigestP.Point) {d B : ℚ} (F : ShortWeak P d B)
    (a : Wide.SetData) (base : Clean P) {n q : ℕ} (hn : n ≤ Weak.Nmax)
    {early retry : ℚ} (he : early ≤ q*(1/10/2^127)) (hr : retry ≤ allowanceAt q/1000) :
    q*(Alt131.c + acceptance P * Wide.mean a n) + early + retry ≤ 3 * allowanceAt q := by
  have hq : (0:ℚ) ≤ (q:ℚ)/2^127 := by positivity
  linarith only [mul_le_mul_of_nonneg_left (weak_price P F a base hn) (Nat.cast_nonneg (α:=ℚ) q),
    floor_allowance q,he,hr,mul_le_mul_of_nonneg_right F.hB hq]

theorem short_price (P : _root_.Alias29.U2754.DigestP.Point) {d B : ℚ} (F : ShortWeak P d B)
    {K : Type} [Fintype K] (ν : Law K) (keys : K → Key) (q : ℕ)
    (hq : 1 ≤ q) (hu : q ≤ 380688)
    (h : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/scaled P) :
    q * Alt131.c + (d+16) * Sm.avg ν keys (q+8)+1/2^344 ≤ allowanceAt q := by
  have t : ((2^40+1024:ℕ):ℚ) * Sm.avg ν keys (q+8) ≤
      ((q+8:ℕ):ℚ) * 16 * Sm.avg ν keys (2^40+1024) := by
    rw [Sm.avg,Sm.avg,←RootGame.mul,←RootGame.mul]
    exact RootGame.mono ν fun k => folded (keys k) _ _ (by omega) (by omega)
  refine le_trans (b:=(q:ℚ)*(99/100/2^127)) ?_ ?_
  · have s := scaled_pos P
    have m : (q:ℚ)+8 ≤ 9*q := by
      have b : (1:ℚ) ≤ q := by exact_mod_cast hq
      linarith
    change Sm.avg ν keys (2^40+1024) ≤ 1/2/scaled P at h
    have v : (2^40+1024:ℚ) * Sm.avg ν keys (q+8) ≤ 9*q*16*(1/2/scaled P) := by
      simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] at t
      exact t.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by norm_num)) (by positivity)))
    have v' : Sm.avg ν keys (q+8) ≤ 9*q*16*(1/2/scaled P)/(2^40+1024) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [v]
    have hd0 : 0 ≤ d+16 := by linarith [F.hd, acc_pos P]
    have hv := mul_le_mul_of_nonneg_left v' hd0
    have m' : (1:ℚ) ≤ q := by exact_mod_cast hq
    linarith only [hv,mul_le_mul_of_nonneg_left F.S (Nat.cast_nonneg q),m']
  · exact floor_allowance q
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
