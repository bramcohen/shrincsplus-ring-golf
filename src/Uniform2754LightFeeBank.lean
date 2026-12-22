import Uniform2754LightFeeArrays

/-! UNTESTED. Each row has a single array certificate independent
of the cold gap. Choosing the identity keeps every price exact.
Rounding gaps down permits sharing conservative upper bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

abbrev Bank := Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → FeeArrays

def Certified (B : Bank) (q : ℕ) (inc : Bool) : Prop :=
  ∀ (d : Fin 4) b s, s+b ≤ q → ∀ k < 16, d ∈ LightMaskList.maskOf k →
    ∀ p y D, p ≤ 25 → y ≤ p → p+D ≤ b →
      (B d b s k p y D).Valid q d (LightMaskList.maskOf k)
        (Partial.due inc d (LightMaskList.maskOf k)).card b s p y D

def indexed (B : Bank) (R q : ℕ) (cut : ℕ → ℕ) (d : Fin 4) (b s k p y D gap : ℕ) :=
  (B d b s k p y D).fee R q b s p D (cut gap)

private def code (m : Mask) := Nat.find (LightMaskList.maskOf_surj m)

private theorem code_eq (k : ℕ) (hk : k < 16) : code (LightMaskList.maskOf k) = k := by
  have h := Nat.find_spec (LightMaskList.maskOf_surj (LightMaskList.maskOf k))
  exact LightMaskList.maskOf_inj _ h.1 k hk h.2

/-- Only the abstract table needs the inverse mask conversion.
The numeric consumer calls indexed directly. -/
def table (B : Bank) (R q : ℕ) (cut : ℕ → ℕ) : FeeTable :=
  fun d m b s => indexed B R q cut d b s (code m)

theorem table_eq (B : Bank) (R q : ℕ) (cut : ℕ → ℕ) (d : Fin 4) (b s k : ℕ) (hk : k < 16) :
    table B R q cut d (LightMaskList.maskOf k) b s = indexed B R q cut d b s k := by
  rw [table, code_eq k hk]

theorem Certified.bound {B : Bank} {q : ℕ} {inc : Bool} (ok : Certified B q inc)
    (R : ℕ) (cut : ℕ → ℕ) (hc : ∀ gap, cut gap ≤ gap) :
    FeeTableBound R q inc (table B R q cut) := by
  intro d m hd b s hs p y D gap hp hy fit
  obtain ⟨k, hk, rfl⟩ := LightMaskList.maskOf_surj m
  rw [table_eq B R q cut d b s k hk]
  have row := ok d b s hs k hk hd p y D hp hy (by omega)
  exact row.gap_le hs (by omega) R (hc gap)

#print axioms Certified.bound
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
