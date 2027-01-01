import Uniform2754LateProductEndBound
import Uniform2754LateIncompleteBound
import Uniform2754ChainPrefixProofBeginning

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix

open Paired.Forest.Single.Prefix.Mixed.Ending
open Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024


theorem end_valid {a : Params} (h : bankOK a) : a.bank.valid := by
  apply Bank.large.valid
  unfold Bank.large Params.bank
  simp only [one_le_div (by positivity : (0:ℚ) < 2^22)]
  unfold bankOK at h
  exact_mod_cast h

theorem end_scale {n u : ℕ} (lo : 7 ≤ n) : 2^212 ≤ normalizer u n := by
  have d : 2^20 ≤ (4096:ℕ)^n :=
    (show 2^20 ≤ (4096:ℕ)^7 by decide).trans (Nat.pow_le_pow_right (by decide) lo)
  have h : 1 ≤ denominator 8 n := by
    change 0 < 4 * (32400:ℕ)^(n+1)
    positivity
  change 2^212 ≤ 4096^n * (denominator 8 n * 2^192)
  exact (show 2^212 ≤ 2^20*(1*2^192) by decide).trans
    (Nat.mul_le_mul d (Nat.mul_le_mul_right _ h))

def LastRows (C : Witness) (n u c : ℕ) : Prop :=
  Dominated n (normalizer u n) (proposed n u c 8).bank
    (fun i k => (costAt C 8 i k : ℚ)/2^212)
    (finalPage n u c (tariff n u c)).detailed

theorem root_of_last (W : ℕ → ℕ → ℕ → Witness)
    (checks : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 → terminalCheck (W n u c) n u c = true)
    (setup : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
      bankOK (proposed n u c 8) ∧ (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits)
    (earlier : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
      2^212 ≤ normalizer u n → LastRows (W n u c) n u c →
      starting u n false (decode (normalizer u n)
        (atBlock u n 8 (allFine n) (finalPage n u c (tariff n u c)) 0).detailed) ≤
        ((price n u c : ℚ)+1)/2^192) : RootBound := by
  intro n u c hu lo hn hc
  obtain ⟨bank,fit⟩ := setup n u c hu lo hn hc
  have rows := end_dominated (C := W n u c) hu hn hc (end_valid bank) fit (checks n u c hu lo hn hc)
  have start := earlier n u c hu lo hn hc (end_scale lo) rows
  rw [beginningEq] at start
  exact start

#print axioms root_of_last
end Uniform2754.LateProduct
