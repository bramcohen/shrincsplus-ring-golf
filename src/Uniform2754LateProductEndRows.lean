import Uniform2754LateProductTerminal
import Uniform2754LateProductSetup
import Uniform2754LateProductDotPack
import Uniform2754LateProductKH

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


theorem endSpec : EndSpec H := ⟨H_eq, H_support, H_zero⟩

def lastEntry (g : EndRate) (n u c k : ℕ) (a : Params) (i : Bool) (e : ℕ) :=
  let part := fun o => g c k e 0 i o * fastPeak n u c a (k+e) o
  ceilRatio (part false + part true) (4*32400^(k+e+1))

theorem lastEntry_le {n u c k e : ℕ} (a : Params) (i : Bool) :
    finalTable H n u c k a i e 0 ≤ (lastEntry H n u c k a i e : ℚ) / 2^212 := by
  let v := fun o => H c k e 0 i o * fastPeak n u c a (k+e) o
  let d := 4*32400^(k+e+1)
  have hd : 0 < d := by unfold d; positivity
  have h : ((v false + v true : ℕ) : ℚ) ≤
      (lastEntry H n u c k a i e : ℚ) * (d : ℚ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (ceiling_ge _ _ hd)
  have den : denominator 8 (k+e+0) = d := by
    unfold denominator d
    rfl
  unfold finalTable
  rw [den, Fintype.sum_bool, Nat.add_zero, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < d), add_comm]
  simpa only [v,Nat.cast_add,Nat.cast_mul] using h

theorem final_under {n u c k x : ℕ} {a : Params} {i : Bool} {g : EndRate}
    (eq : ∀ e ≤ n-k, ∀ o, g c k e 0 i o = H c k e 0 i o)
    (ok : Dot.pack (n-k+1) (lastEntry g n u c k a i) = some x) :
    Under (n-k) (finalTable H n u c k a i) (scaled (readCell (n-k+1) x)) := by
  intro e l hel
  by_cases hl : l = 0
  · subst l
    have he : e ≤ n-k := by omega
    have read : readCell (n-k+1) x e 0 = lastEntry g n u c k a i e := by
      simpa only [readCell,Nat.mul_zero,Nat.add_zero,Digits.get,Digits.base,Dot.base] using
        Dot.pack_get ok e (by omega)
    unfold scaled
    rw [read]
    simpa only [lastEntry,eq e he] using
      (lastEntry_le (n:=n) (u:=u) (c:=c) (k:=k) (e:=e) a i)
  simp only [finalTable,H_zero (Nat.pos_of_ne_zero hl),Nat.cast_zero,zero_mul,
    sum_const_zero,zero_div,scaled]
  positivity

theorem final_certified {n u c k : ℕ} {i : Bool} {g : EndRate}
    (eq : ∀ e ≤ n-k, ∀ o, g c k e 0 i o = H c k e 0 i o)
    (fit : (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits)
    (ok : lastOK Dot.pack g (fastPeak n u c (proposed n u c 8)) n u c i k = true) :
    Certified (n-k) u 8 (finalFactors (proposed n u c 8)).val
      (finalTable H n u c k (proposed n u c 8) i)
      ((costAt (costs n u c) 8 i k : ℚ)/2^212) := by
  let a := proposed n u c 8
  change accepts (factorsToRates (finalFactors a) u 8) (n-k) (costAt (costs n u c) 8 i k)
    (Dot.pack (n-k+1) (lastEntry g n u c k a i)) = true at ok
  unfold accepts at ok
  split at ok
  · contradiction
  rename_i x hx
  split at ok
  · contradiction
  rename_i v hv
  obtain ⟨W,rows,ends⟩ := certify (finalFactors a).safe (adequate _ _ _ fit)
    (final_under eq hx) hv
  refine ⟨W,rows,fun ys hy hl => (ends ys hy hl).trans ?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.le_of_succ_le (of_decide_eq_true ok))) (by positivity)

#print axioms final_certified
end Uniform2754.LateProduct
