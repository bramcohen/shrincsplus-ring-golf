import TrioWindowActual
import TrioWindowFresh
import TrioWindowSwap
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
variable (i : Fin 31) (D : Finset (Fin (load i))) (B : Helpers i) (R : Matrix (load i))
def capC : ℕ → ℚ
  | 16 => 2870
  | 17 => 3237
  | 18 => 3642
  | _ => 0
def capA : ℕ → ℚ
  | 16 => 59584
  | 17 => 69013
  | 18 => 79596
  | _ => 0
def capB (q : ℕ) : ℚ :=
    let r := ((q-4:ℕ):ℚ)
    (8+r)^2+(2*(8+r)+r)*r*(q-1:ℚ)*12/2048
theorem allowed (q : ℕ) (hq : q=16 ∨ q=17 ∨ q=18) :
    0 ≤ capC q ∧ bound ((q-4:ℕ):ℚ) ≤ capC q ∧
    capA q * capB q * capC q ≤ squareCeiling q := by
  rcases hq with rfl|rfl|rfl <;> decide +kernel

def prefixAB (Y : Helpers i) :=
  (earlyKeys i (mix D B Y) R).card * middleWidth i (mix D B Y) R
def before (Y : Helpers i) := univ.sup fun x => prefixAB i D B R (switch D Y x)
def prefixGoal := ∀ E : Finset (Fin (load i)), E.card=4 → ∀ P, marked E P → ∀ S,
    umean (Helpers i) (fun Y => ((before i E P S Y):ℚ)^2) ≤ capA (load i) * capB (load i)
theorem boundTail (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (hD : D.card=4) (Y : Helpers i) :
    umean (Fin (load i) → Suf) (fun x =>
      ((lateKeys i (mix D B (switch D Y x)) R).card:ℚ)^2) ≤ capC (load i) := by
  let o j := if j ∈ D then (wire (B j)).val else (wire (Y j)).val/32768
  have card : Dᶜ.card = load i-4 := by simp [card_compl,hD]
  apply (actualSecond i D o (fun x => mix D B (switch D Y x)) (fun _ => R) hi hD ?_).trans
  · rw [card]
    exact (allowed _ hq).2.1
  intro x j
  by_cases hj : j ∈ D
  · simp [mix,o,hj]
  simp [mix,o,switch,hj,switchWire,replace]
theorem integrateTail (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (hD : D.card=4) (hf : umean (Helpers i) (fun Y => ((before i D B R Y):ℚ)^2) ≤
      capA (load i) * capB (load i)) :
    umean (Helpers i) (fun Y => productSquare i (mix D B Y) R) ≤ squareCeiling (load i) := by
  apply le_trans _ (allowed _ hq).2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (allowed _ hq).1)
  rw [averageSwitch D,←umean_mul_right]
  apply umean_mono
  intro Y
  apply le_trans _ (mul_le_mul_of_nonneg_left (boundTail i D B R hi hq hD Y) (sq_nonneg _))
  rw [←umean_mul_left]
  apply umean_mono
  intro x
  have top : prefixAB i D B R (switch D Y x) ≤ before i D B R Y :=
    le_sup (f:=fun z => prefixAB i D B R (switch D Y z)) (mem_univ x)
  unfold productSquare
  rw [Nat.cast_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr top) 2) (sq_nonneg _)

theorem estimatePrefix (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : prefixGoal i) : jointEstimate i := by
  apply estimateFresh
  intro E hE P hp
  have swap (f : Helpers i → Matrix (load i) → ℚ) :
      umean (Helpers i) (fun Y => umean _ (f Y)) =
        umean (Matrix (load i)) (fun S => umean _ (fun Y => f Y S)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
  rw [swap (fun Y => productSquare i (mix E P Y))]
  apply le_trans _ (umean_const (Matrix (load i)) _).le
  exact umean_mono fun S => integrateTail i E P S hi hq hE (h E hE P hp S)
#print axioms estimatePrefix
end Window
end
end Short2755.Primary.TrioCross
