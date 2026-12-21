import Uniform2754LightTerminalSource
import Uniform2754LightRowTerm
import Uniform2754LightRowTermAt
/-!
UNTESTED (not built by the author).

`TerminalSource` and `FirstSource` from an upper fee table.  `rowRHS` is the row bound of `rowTerm_le` /
`rowTermAt_le` for a table `U` given per window; if `cached * F <= U` entrywise and the digit satisfies the ceiling
condition for the sum of `rowRHS` over the valid rows, the source premise holds.  With `F = feeDen q` and
`U = cachedUpper` the remaining obligation is only the digit condition (3999 times the ceiling of `2^144` times the row
sum is at most `L`).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

def rowRHS (R : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (x F : ℕ)
    (U : Window → Fin 4 → ℕ → Mask → ℕ → ℕ) : ℚ :=
  (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
      (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x : ℚ) *
    ((∑ r ∈ range 5, ∑ d : Fin 4,
      ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then (x/(q+1)) else (x%(q+1))) + 1),
        ∑ m ∈ Paired.Duty.selected d h j with (Partial.due h d m).card = r,
          WideFinal.weight 5 (Event.width i) w.k (fun t : Bool => if t then (x/(q+1)) else (x%(q+1))) q
            (q - (WideFinal.advance w (x%(q+1)) (x/(q+1))).k) ((x%(q+1))+(x/(q+1))) s
            (Partial.due h d m) m * U (WideFinal.advance w (x%(q+1)) (x/(q+1))) d s m r : ℕ) : ℚ) /
    (((4096^((x%(q+1))+(x/(q+1))) : ℕ) : ℚ) *
      ((8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R : ℕ) : ℚ) * (F : ℚ))

theorem terminalSource_of_upper (q : ℕ) (L : Bool → Window → ℕ) (F : ℕ) (hF : 0 < F)
    (U : Window → Fin 4 → ℕ → Mask → ℕ → ℕ)
    (hU : ∀ z d s m r, WideFinal.cached gridUnit q d z s m r * F ≤ U z d s m r)
    (hL : ∀ i h w, domain q w →
      3999 * ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then rowRHS gridUnit i q h false w x F U else 0)⌉₊ ≤ L h w) :
    TerminalSource q L := by
  refine terminalSource_of_rows q L (fun i h w x => rowRHS gridUnit i q h false w x F U) ?_ hL
  intro i h w _ x _ _
  exact rowTerm_le gridUnit (by unfold gridUnit; positivity) i q h w x F hF (U (WideFinal.advance w (x%(q+1)) (x/(q+1))))
    (fun d s m r => hU _ d s m r)

theorem firstSource_of_upper (q : ℕ) (L : Window → ℕ) (F : ℕ) (hF : 0 < F)
    (U : Window → Fin 4 → ℕ → Mask → ℕ → ℕ)
    (hU : ∀ z d s m r, WideFinal.cached gridUnit q d z s m r * F ≤ U z d s m r)
    (hL : ∀ i w, domain q w →
      ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then rowRHS gridUnit i q false true w x F U else 0)⌉₊ ≤ L w) :
    FirstSource q L := by
  refine firstSource_of_rows q L (fun i w x => rowRHS gridUnit i q false true w x F U) ?_ hL
  intro i w _ x _ _
  exact rowTermAt_le gridUnit (by unfold gridUnit; positivity) i q false true w x F hF (U (WideFinal.advance w (x%(q+1)) (x/(q+1))))
    (fun d s m r => hU _ d s m r)

#print axioms terminalSource_of_upper
#print axioms firstSource_of_upper
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
