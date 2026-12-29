import Uniform2752InteriorBands
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases

/-! A partition by the maximum adjusted exit count. The first band
includes zero. Band membership uses only the count, branch and first
date, so the partition works before any rounding or averaging. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {q m e f : ℕ} {d : Fin 6}

theorem cap_pos (hq : 0 < q) (he : e ∈ caps q d) : 0 < e := by
  simp only [caps, List.mem_append, List.mem_filter, List.mem_singleton] at he
  rcases he with ⟨mem,_⟩ | rfl
  · fin_cases d <;> simp [menu] at mem <;> omega
  · exact hq

def InBand (q : ℕ) (d : Fin 6) (m e : ℕ) : Prop :=
  (prev q d e = 0 ∨ prev q d e < m) ∧ m ≤ e

theorem prev_ge (hf : f ∈ caps q d) (lt : f < e) : f ≤ prev q d e :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨List.mem_toFinset.mpr hf,lt⟩)

theorem InBand.le (b : InBand q d m e) (hq : 0 < q) (hf : f ∈ caps q d)
    (hm : m ≤ f) : e ≤ f := by
  apply le_of_not_gt
  intro lt
  have := prev_ge hf lt
  have := cap_pos hq hf
  rcases b.1 with h|h <;> omega

theorem unique_band (hq : 0 < q) (d : Fin 6) (hm : m ≤ q) :
    ∃! e, e ∈ caps q d ∧ InBand q d m e := by
  obtain ⟨e,he,lo,hi⟩ := first_cover q d (m := max 1 m) (by omega) (by omega)
  have h : InBand q d m e := by unfold InBand; omega
  refine ⟨e,⟨he,h⟩,?_⟩
  rintro f ⟨hf,b⟩
  exact le_antisymm (b.le hq he h.2) (h.le hq hf b.2)

/-- The first nine blocks are capped. Width 16 gets two extra
exits in block zero. -/
def extra (k : Fin 3) (b : Fin 9) : ℕ := if k = 0 ∧ b = 0 then 2 else 0

def adjusted (k : Fin 3) (exits : Fin 9 → ℕ) : ℕ :=
  univ.sup fun b => exits b - extra k b

theorem adjusted_le {k : Fin 3} {exits : Fin 9 → ℕ} :
    adjusted k exits ≤ e ↔ ∀ b, exits b ≤ e + extra k b := by
  simp only [adjusted, Finset.sup_le_iff, mem_univ, forall_const, Nat.sub_le_iff_le_add]

theorem adjusted_bound {k : Fin 3} {exits : Fin 9 → ℕ} (h : ∀ b, exits b ≤ q) :
    adjusted k exits ≤ q :=
  adjusted_le.mpr fun b => (h b).trans (Nat.le_add_right _ _)

/-- A later band requires at least one violation of the previous
cap. In the first band there is no lower test. -/
theorem inBand_iff_blocks {k : Fin 3} {exits : Fin 9 → ℕ} :
    InBand q d (adjusted k exits) e ↔
      (prev q d e = 0 ∨ ∃ b, prev q d e + extra k b < exits b) ∧
      ∀ b, exits b ≤ e + extra k b := by
  rw [InBand, adjusted_le, lt_iff_not_ge, adjusted_le, not_forall]
  simp only [not_le]

#print axioms inBand_iff_blocks

abbrev Case := Bool × ℕ × ℕ

structure PathKey where
  triple : Bool
  date : ℕ
  exits : ℕ

def PathKey.Valid (p : PathKey) (k : Fin 3) (q : ℕ) : Prop :=
  p.date ∈ dates k p.triple ∧ p.exits ≤ q

def PathKey.Matches (p : PathKey) (plan : Plan) (k : Fin 3) (q : ℕ) (c : Case) : Prop :=
  c.1 = p.triple ∧ c.2.2 = p.date ∧
    InBand q (plan k q p.triple p.date) p.exits c.2.1

theorem PathKey.unique {p : PathKey} {k : Fin 3} (valid : p.Valid k q)
    (plan : Plan) (hq : 0 < q) :
    ∃! c, c ∈ cases plan k q ∧ p.Matches plan k q c := by
  obtain ⟨e,⟨he,h⟩,one⟩ := unique_band hq (plan k q p.triple p.date) valid.2
  refine ⟨(p.triple,e,p.date),⟨mem_cases.mpr ⟨valid.1,he⟩,rfl,rfl,h⟩,?_⟩
  rintro ⟨t,f,j⟩ ⟨mem,ht,hj,b⟩
  change t = p.triple at ht
  change j = p.date at hj
  subst t j
  rw [one f ⟨(mem_cases.mp mem).2,b⟩]

variable {ι : Type} {k : Fin 3}

/-- Assign each path its full mass in its own band. -/
def schedule (plan : Plan) (k : Fin 3) (q : ℕ) (paths : Finset ι)
    (key : ι → PathKey) (mass : ι → ℚ) (c : Case) : ℚ :=
  ∑ i ∈ paths, if (key i).Matches plan k q c then mass i else 0

theorem schedule_nonneg (plan : Plan) (k : Fin 3) (q : ℕ) {paths : Finset ι}
    (key : ι → PathKey) {mass : ι → ℚ} (pos : ∀ i ∈ paths, 0 ≤ mass i) (c : Case) :
    0 ≤ schedule plan k q paths key mass c := by
  apply sum_nonneg
  intro i hi
  split
  · exact pos i hi
  · exact le_rfl

theorem schedule_sum (plan : Plan) (hq : 0 < q) {paths : Finset ι}
    {key : ι → PathKey} (mass : ι → ℚ)
    (valid : ∀ i ∈ paths, mass i ≠ 0 → (key i).Valid k q) :
    ∑ c ∈ cases plan k q, schedule plan k q paths key mass c = ∑ i ∈ paths, mass i := by
  unfold schedule
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : mass i = 0
  · simp [h]
  obtain ⟨c,⟨hc,hit⟩,unique⟩ := PathKey.unique (valid i hi h) plan hq
  rw [sum_eq_single_of_mem c hc, if_pos hit]
  intro b hb ne
  exact if_neg fun matchB => ne (unique b ⟨hb,matchB⟩)

#print axioms PathKey.unique
#print axioms schedule_nonneg
#print axioms schedule_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
