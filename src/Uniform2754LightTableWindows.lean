import Uniform2754LightTableDot
import Uniform2754LightDotWindows

/-! UNTESTED. Terminal and first sources from an explicit stored price table.  `tableLoop` is the dot loop with the
stored table `T` in place of `tariffPrice`; `terminalSource_of_tables` and `firstSource_of_tables` take, for every
window of the domain, a `TableBound` certificate (`tariffPrice <= T` on active rows of positive arrival) and the single
window Boolean on `tableLoop`, so the kernel never evaluates `tariffPrice` inside the window loop.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section

def tableLoop (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun x =>
    if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then digitArrival i q w x * T x else 0) ((q+1)^2)

theorem tableLoop_eq (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :
    tableLoop i q w T = ∑ x ∈ range ((q+1)^2),
      if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then digitArrival i q w x * T x else 0 :=
  lightSumTo_eq _ _

theorem terminalSource_of_tables (q : ℕ) (L : Bool → Window → ℕ)
    (T : Fin 3 → Bool → Window → ℕ → ℕ)
    (bound : ∀ i h w, domain q w → TableBound i q h false w (T i h w))
    (win : windowsAll q (fun w => decide (∀ (i : Fin 3) (h : Bool),
      2^144 * tableLoop i q w (T i h w) ≤ (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    TerminalSource q L :=
  terminalSource_of_digitRows q L fun i h w hw =>
    digitRows_of_table i q h false w _ (T i h w) (bound i h w hw) (by
      have := of_decide_eq_true (windowsAll_sound win w hw) i h
      rwa [tableLoop_eq] at this)

theorem firstSource_of_tables (q : ℕ) (L : Window → ℕ)
    (T : Fin 3 → Window → ℕ → ℕ)
    (bound : ∀ i w, domain q w → TableBound i q false true w (T i w))
    (win : windowsAll q (fun w => decide (∀ i : Fin 3,
      2^144 * tableLoop i q w (T i w) ≤ L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L :=
  firstSource_of_digitRows q L fun i w hw =>
    digitRows_of_table i q false true w _ (T i w) (bound i w hw) (by
      have := of_decide_eq_true (windowsAll_sound win w hw) i
      rwa [tableLoop_eq] at this)

#print axioms terminalSource_of_tables
#print axioms firstSource_of_tables
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
