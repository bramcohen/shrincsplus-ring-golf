import Uniform2752CarryTable
import Uniform2754Shortage
import Uniform2752BridgeStrict
import Uniform2752Bridge
namespace Uniform2752.FreshRetry
open Finset ShrincsGolfCandidate.Match
open Uniform2753.CountScreen.Rates (loss)
open CountScreen (data)
open CarryPath (Table Policy Outside share)
set_option autoImplicit false
structure Row (Ω : Type) (i : ℕ) where
 Prefix : Type
 finite : Fintype Prefix
 inhabited : Nonempty Prefix
 size : ℕ
 split : Ω ≃ Prefix × Table size
 State : Type
 address : Prefix → (Fin (data i).offers ↪ Fin size)
 policy : Prefix → Policy i State
 init : (p : Prefix) → Outside (address p) → State
 short : Ω → Prop
variable {Ω : Type} {i : ℕ}
def Row.stops (r : Row Ω i) (ω : Ω) : Prop :=
 let p := (r.split ω).1
 CarryPath.stops (r.address p) (r.policy p) (r.init p) (r.split ω).2
def Row.fails (r : Row Ω i) (ω : Ω) : Prop := r.short ω ∨ r.stops ω
variable [Fintype Ω]
theorem Row.le (r : Row Ω i) (hi : i < 4) (hs : pr r.short ≤ (loss i : ℝ)) :
  pr r.fails ≤ (share i : ℝ) := by
 let _ := r.finite
 have := r.inhabited
 have hc := (CountScreen.Draw.widths i hi).2.2.2.2.1
 have scan : pr r.stops ≤ (CarryPath.baseline i 0 (data i).offers 14 : ℝ) := by
  rw [← pr_equiv r.split.symm]
  apply pr_prod_le
  intro p
  rw [← CarryPath.signer_probability hi hc (r.address p) (r.policy p) (r.init p)]
  refine pr_mono fun tape h => ?_
  rw [Row.stops, Equiv.apply_symm_apply] at h
  exact (r.policy p).stops_strict _ _ _ _ h
 have bound := (Rat.cast_le (K := ℝ)).mpr (CarryPath.strict_bound hi hc)
 rw [Rat.cast_add] at bound
 exact (pr_or r.short r.stops).trans ((add_le_add hs scan).trans bound)
structure Visit (Ω : Type) [Fintype Ω] where
 row : (i : Fin 4) → Row Ω i.val
 first : pr (row 0).short ≤ (loss 0 : ℝ)
 lower : (j : Fin 3) → JoinTails.Cover j (row j.succ).short
def Visit.fails (v : Visit Ω) (ω : Ω) : Prop :=
 (v.row 0).fails ω ∨ (v.row 1).fails ω ∨ (v.row 2).fails ω ∨ (v.row 3).fails ω
#print axioms Row.le
end Uniform2752.FreshRetry
