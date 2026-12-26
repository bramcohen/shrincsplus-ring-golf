import OwnerMenuPrice

/-! Exponential prices at the three profile roots for one traversal. -/

namespace Uniform2752.TreeCost.Owner
open Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
open Sample (tiers)
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Pay all the reads at the two 512 joins and the 128 root.
This permits a demand selected after seeing the whole sample. -/
theorem top_bound {x : Draw 1183} {a b : ℕ}
    (h : x.Upper (tiers 1139 a b)) (ord : a ≤ b) :
    (top x).Upper (fun _ => 19334 + 2*(4638 + 2*(2366 + 2*b))) := by
  have r := h.cap (d := 512) (by decide) ord 2319
  have q := r.cap (d := 512) (by decide) le_rfl 9667
  have p := q.cap (d := 128) (by decide) le_rfl 722181
  intro t ht
  refine (p t ht).trans_eq ?_
  congr 1
  change _ = 19334 + 2*(4638 + 2*(2366 + 2*b))
  unfold tiers
  split <;> omega

theorem price16 : (top low16).Upper (fun _ => 55834) :=
  top_bound tier16 (by decide)

theorem price32 : (top low32).Upper (fun _ => 58922) :=
  top_bound tier32 (by decide)

theorem price64 : (top low64).Upper (fun _ => 71338) :=
  top_bound tier64 (by decide)

#print axioms price16
#print axioms price32
#print axioms price64
end Uniform2752.TreeCost.Owner
