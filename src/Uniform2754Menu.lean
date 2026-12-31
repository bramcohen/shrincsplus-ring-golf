import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Uniform2754.Menu
open Finset
set_option maxHeartbeats 900000
variable {ι α : Type} [DecidableEq α]
abbrev Quarter := Fin 5
abbrev Half := Quarter × Quarter
structure Site (ι α : Type) where
 seen : Finset ι
 selected : ι
 mem : selected ∈ seen
 val : ℕ → ι → α
 step : ℕ → α → α
 chain : ∀ d < 7, ∀ i ∈ seen, val d i = step d (val (d+1) i)
 clean : ∀ i ∈ seen, ∀ j ∈ seen, val 0 i = val 0 j → i = j
namespace Site
variable (a : Site ι α)
omit [DecidableEq α] in
theorem no_alias (d : ℕ) (hd : d ≤ 7) {i j : ι} (hi : i ∈ a.seen) (hj : j ∈ a.seen)
  (he : a.val d i = a.val d j) : i = j := by
 induction d with
 | zero => exact a.clean i hi j hj he
 | succ d ih =>
   apply ih (by omega)
   rw [a.chain d hd i hi, a.chain d hd j hj, he]
def rivals (d : ℕ) : Finset α := (a.seen.image (a.val d)).erase (a.val d a.selected)
theorem avoid {d : ℕ} (hd : d ≤ 7) {r : α} (hr : r ∉ a.rivals d)
  {i : ι} (hi : i ∈ a.seen) (hn : i ≠ a.selected) : r ≠ a.val d i := by
 intro he
 apply hr
 rw [he,rivals]
 exact mem_erase.mpr ⟨fun eq => hn (a.no_alias d hd hi a.mem eq),mem_image_of_mem _ hi⟩
variable [DecidableEq ι]
def rename (k : ι) (r : α) (v : ι → α) : ι → α := fun i => if i = k then r else v i
theorem renamed {d : ℕ} (hd : d ≤ 7) {r : α} (hr : r ∉ a.rivals d)
  {i j : ι} (hi : i ∈ a.seen) (hj : j ∈ a.seen) :
  rename a.selected r (a.val d) i = rename a.selected r (a.val d) j ↔ i = j := by
 refine ⟨?_,fun h => congrArg _ h⟩
 unfold rename
 by_cases ei : i = a.selected
 · by_cases ej : j = a.selected
   · exact fun _ => ei.trans ej.symm
   · rw [if_pos ei, if_neg ej]
     exact fun h => (a.avoid hd hr hj ej h).elim
 · rw [if_neg ei]
   by_cases ej : j = a.selected
   · rw [if_pos ej]
     exact fun h => (a.avoid hd hr hi ei h.symm).elim
   · rw [if_neg ej]
     exact a.no_alias d hd hi hj
end Site
def m : ℚ := (((2^64 + 130) / 131 : ℕ) : ℚ) / 2^185
def f : ℚ := 1 / 2^128
def c : ℚ := (256/131 + 1/2^51)*f
abbrev Answer := Fin (2^256)
abbrev Label := Fin (2^121) × Fin 131
abbrev Extra := Fin (2^64) × Fin 128 × Fin ((2^64 + 130) / 131)
def label (x : Answer) : Label :=
 (⟨x.val % 2^121, Nat.mod_lt _ (by decide)⟩,
  ⟨x.val / 2^128 % 2^64 % 131, Nat.mod_lt _ (by decide)⟩)
def extra (x : Answer) : Extra :=
 (⟨x.val / 2^192, by have := x.isLt; omega⟩,
  ⟨x.val / 2^121 % 128, Nat.mod_lt _ (by decide)⟩,
  ⟨x.val / 2^128 % 2^64 / 131, by omega⟩)
def fiber (u : Label) : Finset Answer := univ.filter fun x => label x = u
noncomputable def mass (u : Label) : ℚ := (fiber u).card / (2^256 : ℚ)
noncomputable def norm (E : Finset Label) := ∑ x ∈ (univ \ E), mass x
namespace Site
variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
end Site
#print axioms Site.avoid
end Uniform2754.Menu
