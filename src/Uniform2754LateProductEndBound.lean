import Uniform2754LateProductEndRows
import Uniform2754LateProductEndDigits
import Uniform2754LateProductLast
import Uniform2754LateProductAxisProof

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


namespace Axis

def charge (n u c k : ℕ) (i : Bool) (e : ℕ) :=
  let part := fun o => fastH c k e 0 i o * peakAt n u c (k+e) o
  ceilRatio (part false + part true) (4*32400^(k+e+1))

theorem input_bound {n u c k x : ℕ} {i : Bool} (hn : n ≤ 28) (hc : c < 2) (hk : k ≤ n)
    (ok : Dot.pack (n-k+1) (charge n u c k i) = some x) :
    Under (n-k) (finalTable H n u c k (proposed n u c 8) i) (scaled (line x)) := by
  intro e l hel
  by_cases hl : l = 0
  · subst l
    have h : k+e ≤ n := by omega
    have read : line x e 0 = charge n u c k i e := Dot.pack_get ok e (by omega)
    unfold scaled
    rw [read]
    simpa only [lastEntry,charge,fastH_eq _ _ hc (h.trans hn),peakAt_eq _ h] using
      (lastEntry_le (n:=n) (u:=u) (c:=c) (k:=k) (e:=e) (proposed n u c 8) i)
  simp [finalTable,H_zero (Nat.pos_of_ne_zero hl),scaled,line,hl]

theorem certified {n u c k : ℕ} {i : Bool} (hn : n ≤ 28) (hc : c < 2) (hk : k ≤ n)
    (fit : (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits)
    (ok : check Dot.pack fastH (peakAt n u c) n u c i k = true) :
    Certified (n-k) u 8 (finalFactors (proposed n u c 8)).val
      (finalTable H n u c k (proposed n u c 8) i)
      ((costAt (costs n u c) 8 i k : ℚ)/2^212) := by
  let a := proposed n u c 8
  change accept (factorsToRates (finalFactors a) u 8) (n-k) (costAt (costs n u c) 8 i k)
    (Dot.pack (n-k+1) (charge n u c k i)) = true at ok
  unfold accept at ok
  split at ok
  · contradiction
  rename_i x hx
  obtain ⟨fields,le⟩ := Bool.and_eq_true_iff.mp ok
  have hp := adequate (finalFactors a) u 8 fit
  have ends := ends_of_check (d:=n-k) (x:=x) (finalFactors a).safe hp
  refine ⟨_,rows_of_check hp fields (input_bound hn hc hk hx),
    fun ys hy hl => (ends ys hy hl).trans ?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.le_of_succ_le (of_decide_eq_true le))) (by positivity)

end Axis

theorem end_dominated {n u c : ℕ} (hu : Width u) (hn : n ≤ 28) (hc : c < 2)
    (ha : (proposed n u c 8).bank.valid)
    (fit : (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits)
    (checks : terminalCheck n u c = true) :
    Dominated n (normalizer u n) (proposed n u c 8).bank
      (fun i k => (costAt (costs n u c) 8 i k : ℚ)/2^212)
      (finalPage n u c (tariff n u c)).detailed := by
  refine terminal endSpec (fun _ _ _ _ _ _ _ _ => le_rfl) hu hn hc ha ?_
  intro i k hk
  apply Axis.certified hn hc hk fit
  have both := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checks k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  cases i
  · exact both.1
  · exact both.2

#print axioms end_dominated
end Uniform2754.LateProduct
