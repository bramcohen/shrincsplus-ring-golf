import Uniform2752LightStockPrefix
import Uniform2754LightRowChoice

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPrefixChecks` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Independent upper bounds on pooled tiles replace full prefix sums. The root uses only its sparse root check. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

open FittedLoad (Arrivals Tags markedPrefixTotal)

abbrev PrefixBounds := ℕ → Fin 3 → ℕ → ℕ → ℕ

def prefixChecks (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (v : PrefixBounds) (i : Fin 3) (k x : ℕ) :=
  (List.range 7).all fun j =>
    decide (stockPrefix F t tags slots extra T S (j+1) i k x ≤ v (j+1) i k x)

def priceTotals (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (a : ℕ → Fin 3 → ℕ) (i : Fin 3) :=
  F.markedRootCheck t hits i (a 0 i) &&
  (List.range 7).all fun j => markedPrefixTotal t (j+1) i (v (j+1) i) (a (j+1) i)

theorem markedRows_of_prefixChecks (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (S : Stock) (v : PrefixBounds)
    (a : ℕ → Fin 3 → ℕ)
    (tiles : ∀ i, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, prefixChecks F t tags slots extra T S v i k x = true)
    (paid : ∀ i, priceTotals F t hits v a i = true) :
    ∀ b < 8, ∀ i, F.markedRowCheck t hits T (stockWeights F t tags slots extra S) b i (a b i) = true := by
  simp only [priceTotals, Bool.and_eq_true, List.all_eq_true, List.mem_range] at paid
  refine F.markedRows_of_choices t hits T (stockWeights F t tags slots extra S) a (fun i => (paid i).1) ?_
  intro b lo hi i
  cases b with
  | zero => omega
  | succ j =>
    refine Or.inr ⟨v (j+1) i, ?_, (paid i).2 j (by omega)⟩
    intro k hk x hx
    rw [stockPrefix_eq F t tags slots extra T S (j+1) hi i k x (by omega)]
    have h := tiles i k hk x hx
    simp only [prefixChecks, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h j (by omega)

#print axioms markedRows_of_prefixChecks
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
