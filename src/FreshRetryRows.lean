import Uniform2752CarryTable
import Uniform2752TopTree

/-! The four stage charges on one fresh visit. The offer addresses in a
row may depend on previous draws. Different rows can use different splits
of the same random input, so no independence of their failures is needed. -/

namespace Uniform2752.FreshRetry
open Finset ShrincsGolfCandidate.Match
open Uniform2753.CountScreen.Rates (loss)
open CountScreen (data)
open CarryPath (Table Policy Outside share)
set_option autoImplicit false

/-- A scan reads distinct addresses of a fresh table. Both the choice of
addresses and the policy may depend on a separate prefix. The initial
state may additionally read all words outside these addresses. -/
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

/-- Strict screening bounds the actual scan, including a policy that
chooses the covering rule at some steps. A shortage may use the same
table as the scan. Only its marginal probability is needed. -/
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

/-- The first row is the few-time search feeding HT0. Charge its owner
shortage and a separate collision event, at any of the three widths. -/
theorem owner_loss (short owner collision : Ω → Prop) {u : ℕ}
    (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ ω, short ω → owner ω ∨ collision ω)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u)
    (hc : pr collision ≤ 1 / 2^80) : pr short ≤ (loss 0 : ℝ) :=
  (pr_mono covers).trans ((pr_or _ _).trans
    ((add_le_add hs hc).trans (TopTree.bill_le_loss u width)))

/-- The top-tree keygen event is separate. The other three rows carry
the lower-tree shortage certificates on this same sample space. -/
structure Visit (Ω : Type) [Fintype Ω] where
  row : (i : Fin 4) → Row Ω i.val
  first : pr (row 0).short ≤ (loss 0 : ℝ)
  lower : (j : Fin 3) → JoinTails.Cover j (row j.succ).short

def Visit.fails (v : Visit Ω) (ω : Ω) : Prop :=
  (v.row 0).fails ω ∨ (v.row 1).fails ω ∨ (v.row 2).fails ω ∨ (v.row 3).fails ω

/-- The four public strict-screen shares, before multiplying by the
probability of selecting a place. -/
def sumShare : ℚ := share 0 + (share 1 + (share 2 + share 3))

theorem Visit.le (v : Visit Ω) : pr v.fails ≤ (sumShare : ℝ) := by
  have row (j : Fin 3) : pr (v.row j.succ).fails ≤ (share j.succ.val : ℝ) :=
    (v.row j.succ).le j.succ.isLt (v.lower j).loss_le
  unfold sumShare
  push_cast
  refine (pr_or _ _).trans (add_le_add ((v.row 0).le (by decide) v.first) ?_)
  refine (pr_or _ _).trans (add_le_add (row 0) ?_)
  exact (pr_or _ _).trans (add_le_add (row 1) (row 2))

theorem sumShare_bounds : 0 ≤ sumShare ∧ sumShare < 1825541/10^12 := by decide +kernel

#print axioms Row.le
#print axioms owner_loss
#print axioms Visit.le
#print axioms sumShare_bounds

end Uniform2752.FreshRetry
