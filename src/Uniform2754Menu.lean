import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local form of RedPkFReset.Place.card, no_alias and avoid (accepted
1803805f). The lazy lists contain only the examined tickets. The candidate
at degree zero is the finished endpoint, in Uniform12's degree convention. -/
namespace Uniform2754.Menu
open Finset

set_option maxHeartbeats 900000
variable {ι α : Type} [DecidableEq α]

abbrev Quarter := Fin 5
abbrev Half := Quarter × Quarter

/-- A finished lazy list at a single site. Each step uses the same unary
function for every ticket, and a repeated finished value aborts the list. -/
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

theorem card [Fintype ι] (d : ℕ) : (a.rivals d).card ≤ Fintype.card ι - 1 := by
  unfold rivals
  rw [card_erase_of_mem (mem_image_of_mem _ a.mem)]
  exact Nat.sub_le_sub_right (card_image_le.trans (card_le_univ _)) 1

theorem quarter_card (q : Site Quarter α) (d : ℕ) : (q.rivals d).card ≤ 4 := by
  simpa [Quarter] using q.card d

theorem half_card (h : Site Half α) (d : ℕ) : (h.rivals d).card ≤ 24 := by
  simpa [Half,Quarter] using h.card d

theorem avoid {d : ℕ} (hd : d ≤ 7) {r : α} (hr : r ∉ a.rivals d)
    {i : ι} (hi : i ∈ a.seen) (hn : i ≠ a.selected) : r ≠ a.val d i := by
  intro he
  apply hr
  rw [he,rivals]
  exact mem_erase.mpr ⟨fun eq => hn (a.no_alias d hd hi a.mem eq),mem_image_of_mem _ hi⟩

variable [DecidableEq ι]
def rename (k : ι) (r : α) (v : ι → α) : ι → α := fun i => if i = k then r else v i

omit [DecidableEq α] in
theorem undo (k : ι) (r : α) (v : ι → α) :
    rename k (v k) (rename k r v) = v := by
  funext i
  by_cases hi : i = k <;> simp [rename, hi]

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

theorem exact_limits :
    0 ≤ m ∧ 24*m < 1 ∧ m/(1-24*m) ≤ f ∧ m/(1-24*m)+m ≤ c ∧
    2*(m/(1-24*m)) ≤ c := by decide +kernel

abbrev Answer := Fin (2^256)
abbrev Label := Fin (2^121) × Fin 131
abbrev Extra := Fin (2^64) × Fin 128 × Fin ((2^64 + 130) / 131)

/-- The two components are the low 121 bits and the reduced third limb. -/
def label (x : Answer) : Label :=
  (⟨x.val % 2^121, Nat.mod_lt _ (by decide)⟩,
   ⟨x.val / 2^128 % 2^64 % 131, Nat.mod_lt _ (by decide)⟩)

/-- Discarded bits and high quotient suffice to distinguish raw preimages. -/
def extra (x : Answer) : Extra :=
  (⟨x.val / 2^192, by have := x.isLt; omega⟩,
   ⟨x.val / 2^121 % 128, Nat.mod_lt _ (by decide)⟩,
   ⟨x.val / 2^128 % 2^64 / 131, by omega⟩)

theorem recover {x y : Answer} (h : label x = label y) (e : extra x = extra y) : x = y := by
  simp only [label, extra, Prod.mk.injEq, Fin.mk.injEq] at h e
  apply Fin.ext
  omega

def fiber (u : Label) : Finset Answer := univ.filter fun x => label x = u

theorem size (u : Label) : (fiber u).card ≤ 2^64 * (128 * ((2^64+130)/131)) := by
  have h := Finset.card_le_card_of_injOn (s := fiber u) (t := univ) extra
    (fun _ _ => mem_univ _) (by
      intro x hx y hy he
      exact recover ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
  simpa only [Extra, card_univ, Fintype.card_prod, Fintype.card_fin] using h

noncomputable def mass (u : Label) : ℚ := (fiber u).card / (2^256 : ℚ)

theorem mass_le (u : Label) : mass u ≤ m := by
  unfold mass
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (size u))
    (show (0 : ℚ) ≤ 2^256 by decide +kernel)).trans ?_
  decide +kernel

private theorem partition_by {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    (g : β → γ) : (univ : Finset β).card = ∑ u, (univ.filter fun x => g x = u).card :=
  card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g) (fun x _ => mem_univ (g x))

theorem mass_one : ∑ u, mass u = 1 := by
  have h : (univ : Finset Answer).card = ∑ u, (fiber u).card :=
    partition_by label
  unfold mass
  rw [← sum_div, ← Nat.cast_sum, ← h, card_univ, Fintype.card_fin]
  decide +kernel

/-- A single masked coordinate under the restricted product law. -/
noncomputable def norm (E : Finset Label) := ∑ x ∈ (univ \ E), mass x

theorem norm_le {E : Finset Label} (h : E.card ≤ 24) : 1 - 24*m ≤ norm E := by
  unfold norm
  rw [sum_sdiff_eq_sub (subset_univ E),mass_one]
  apply sub_le_sub_left
  refine (sum_le_sum (s := E) (fun x _ => mass_le x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ exact_limits.1
  exact (Nat.cast_le.mpr h).trans (by decide +kernel)

theorem charge {E : Finset Label} (h : E.card ≤ 24) (u : Label) :
    0 < norm E ∧ mass u / norm E ≤ f ∧ mass u / norm E + m ≤ c ∧ 2*(mass u / norm E) ≤ c := by
  obtain ⟨hm,hl,hf,hc,hd⟩ := exact_limits
  have hp := sub_pos.mpr hl
  have he := norm_le h
  have hn := hp.trans_le he
  have b := (div_le_div_of_nonneg_right (mass_le u) hn.le).trans
    (div_le_div_of_nonneg_left hm hp he)
  exact ⟨hn,b.trans hf,(add_le_add_left b m).trans hc,
    (mul_le_mul_of_nonneg_left b (by decide +kernel)).trans hd⟩
namespace Site
variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
/-- Equality of an ordered pair of children survives simultaneous changes
of the selected labels. In particular, moving the selected left label in
every losing use of it does not merge or split memo keys. -/
theorem pair_keys (a : Site ι α) (b : Site κ α)
    {x y : α} (hx : x ∉ a.rivals 0) (hy : y ∉ b.rivals 0)
    {i j : ι} {k l : κ} (hi : i ∈ a.seen) (hj : j ∈ a.seen)
    (hk : k ∈ b.seen) (hl : l ∈ b.seen) :
    (rename a.selected x (a.val 0) i, rename b.selected y (b.val 0) k) =
    (rename a.selected x (a.val 0) j, rename b.selected y (b.val 0) l) ↔
    (a.val 0 i,b.val 0 k) = (a.val 0 j,b.val 0 l) := by
  rw [Prod.mk.injEq,Prod.mk.injEq,a.renamed (by decide) hx hi hj,b.renamed (by decide) hy hk hl]
  exact ⟨fun ⟨e,h⟩ => ⟨congrArg _ e,congrArg _ h⟩,fun ⟨e,h⟩ =>
    ⟨a.no_alias _ (by decide) hi hj e,b.no_alias _ (by decide) hk hl h⟩⟩
end Site

private theorem restrict_eq {β : Type} [DecidableEq β] [Fintype β]
    {E : Finset β} {P Q : β → ℚ}
    (hp : 0 < ∑ y ∈ univ \ E, P y) (hn : 0 < ∑ y ∈ univ \ E, Q y)
    (x : β) (h : ∀ y ∉ E, P x * Q y = Q x * P y) :
    P x / (∑ y ∈ univ \ E, P y) = Q x / (∑ y ∈ univ \ E, Q y) := by
  rw [div_eq_div_iff hp.ne' hn.ne', mul_sum,mul_sum]
  exact sum_congr rfl (fun y hy => h y (mem_sdiff.mp hy).2)

/-- P is the unnormalized joint mass of the fixed released history and one
hidden coordinate. A weight-preserving relabeling after removing that
coordinate's raw fiber gives the cross-product equation. It suffices even
when the precise mass of the released history is unknown. -/
theorem conditional [Fintype ι] (a : Site ι Label) (d : ℕ)
    (hc : Fintype.card ι ≤ 25) (P : Label → ℚ)
    (hp : 0 < ∑ x ∈ univ \ a.rivals d, P x)
    (cross : ∀ x ∉ a.rivals d, ∀ y ∉ a.rivals d, P x * mass y = mass x * P y)
    (x : Label) (hx : x ∉ a.rivals d) :
    let p := P x / ∑ y ∈ univ \ a.rivals d, P y
    p = mass x / norm (a.rivals d) ∧ p ≤ f ∧ p + m ≤ c ∧ 2*p ≤ c := by
  have hk : (a.rivals d).card ≤ 24 := (a.card d).trans (Nat.sub_le_sub_right hc 1)
  obtain ⟨hn,rest⟩ := charge hk x
  have he : P x / (∑ y ∈ univ \ a.rivals d, P y) = mass x / norm (a.rivals d) :=
    restrict_eq (Q := mass) hp hn x (cross x hx)
  dsimp only
  rw [he]
  exact ⟨rfl,rest⟩

/-- It is enough to supply a transport of reduced histories preserving the
weight of all other coordinates. Raw answer fibers can have unequal sizes. -/
theorem from_transport [Fintype ι] (a : Site ι Label) (d : ℕ)
    (hc : Fintype.card ι ≤ 25)
    (Hist : Label → Type) [∀ x, Fintype (Hist x)]
    (other : ∀ x, Hist x → ℚ)
    (move : ∀ x ∉ a.rivals d, ∀ y ∉ a.rivals d,
      ∃ e : Hist x ≃ Hist y, ∀ h, other x h = other y (e h))
    (x : Label) (hx : x ∉ a.rivals d) :
    let P := fun y => ∑ h, mass y * other y h
    0 < (∑ y ∈ univ \ a.rivals d, P y) →
    let p := P x / ∑ y ∈ univ \ a.rivals d, P y
    p = mass x / norm (a.rivals d) ∧ p ≤ f ∧ p + m ≤ c ∧ 2*p ≤ c := by
  intro P hp
  apply conditional a d hc P hp _ x hx
  intro u hu v hv
  obtain ⟨e,he⟩ := move u hu v hv
  have eq : (∑ h, other u h) = ∑ h, other v h :=
    (sum_congr rfl (fun h _ => he h)).trans (e.sum_comp (other v))
  unfold P
  rw [← mul_sum, ← mul_sum,eq,mul_assoc,mul_comm _ (mass v)]

#print axioms Site.pair_keys
#print axioms Site.avoid
#print axioms from_transport
#print axioms mass_one
end Uniform2754.Menu
