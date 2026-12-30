import Uniform2752LargeFirstFixed
import Uniform2752LargeFirstGate
import Uniform2752LargeFirstRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000

def past (extra : Bool) (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints false extra).filter (· < e)).sup id
theorem first_bracket_iff {extra : Bool} {e m : ℕ} (he : e ∈ MiddleBand.endpoints false extra) :
    MiddleBand.bracket (MiddleBand.endpoints false extra) m e ↔
      m ≤ e ∧ (e = 1 ∨ past extra e < m) := by
  have first : 1 ∈ MiddleBand.endpoints false extra := by simp [MiddleBand.endpoints]
  have pos : ∀ f ∈ MiddleBand.endpoints false extra, 1 ≤ f := by
    intro f hf
    cases extra <;> simp [MiddleBand.endpoints] at hf <;> omega
  constructor
  · rintro ⟨h,least⟩
    refine ⟨h,?_⟩
    by_cases h1 : e = 1
    · exact Or.inl h1
    right
    have hm : 0 < m := by
      have := pos e he
      by_contra! z
      have := least 1 first (by omega)
      omega
    suffices past extra e ≤ m - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro f hf
    obtain ⟨mem,lt⟩ := mem_filter.mp hf
    change f ≤ m - 1
    by_contra! gt
    exact (not_le.mpr lt) (least f mem (by omega))
  · rintro ⟨h,one | gt⟩
    · exact ⟨h,fun f hf _ => one.le.trans (pos f hf)⟩
    refine ⟨h,fun f hf mf => ?_⟩
    by_contra! lt
    have le : f ≤ past extra e := Finset.le_sup (f := id) (mem_filter.mpr ⟨hf,lt⟩)
    omega


def localCap (k : Fin 3) (e : ℕ) (z : Fin 11) (i j : Fin 34 × Fin 8) (u : Fin 15) :=
  z.val < 9 → i.1.val + u.val - j.1.val -
    (if k.val = 0 ∧ z.val = 0 then 2 else 0) ≤ e

theorem within_iff (k : Fin 3) (e : ℕ) (t : Timeline) :
    within (localCap k e) t.state t.arrivals ↔ univ.sup (t.adjust k) ≤ e := by
  rw [Finset.sup_le_iff]
  constructor
  · intro h z _
    exact h ⟨z.val,by omega⟩ z.isLt
  · intro h z hz
    exact h ⟨z.val,hz⟩ (mem_univ _)

abbrev Flow := Fin 11 → Pieces FirstState (Fin 15)

/-- At both limits use the same prices. Only the allowed exits change. -/
def FiltersAt (k : Fin 3) (B : Flow) (b : Bool) (e : ℕ) :=
  ∀ z i j u,
    (B z).x b i j u = (if localCap k e z i j u then (B z).x true i j u else 0) ∧
    (B z).y b i j u = (if localCap k e z i j u then (B z).y true i j u else 0)

def pathBill (k : Fin 3) (q : ℕ) (B : Flow) (b : Bool) (g : FirstState → ℚ)
    (n : ℚ) (t : Timeline) :=
  historyCost b (firstMass k q) g n B t.state t.arrivals

theorem filtered_bill {k : Fin 3} {B : Flow} {b : Bool} {e : ℕ} (h : FiltersAt k B b e)
    (q : ℕ) (g : FirstState → ℚ) (n : ℚ) (t : Timeline) :
    pathBill k q B b g n t =
      @ite ℚ (univ.sup (t.adjust k) ≤ e) (Classical.propDecidable _) (pathBill k q B true g n t) 0 := by
  have hf := filter_cost (firstMass k q) g n B b true (localCap k e)
    (fun z i j u => (h z i j u).1) (fun z i j u => (h z i j u).2) t.state t.arrivals
  rw [within_iff] at hf
  exact hf

theorem bill_cut {k : Fin 3} {q e : ℕ} {B : Flow}
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (g : FirstState → ℚ) (n : ℚ) (t : Timeline) :
    pathBill k q B true g n t - (if e = 1 then 0 else pathBill k q B false g n t) =
      if admissible k q e t then pathBill k q B true g n t else 0 := by
  by_cases h : (t.state 0).2 = 0
  · have hdiff := cut_diff _ _ (decide (e = 1)) _ _
      (filtered_bill down q g n t) (filtered_bill up q g n t)
    simpa only [admissible,h,true_and,first_bracket_iff he,decide_eq_true_eq,not_le] using hdiff
  · have z : firstMass k q (t.state 0) = 0 := by simp [firstMass,h]
    simp [admissible,h,pathBill,historyCost,z]

def pathEquiv : ((Fin 12 → FirstState) × (Fin 11 → Fin 15)) ≃ Timeline where
  toFun p := ⟨p.1,p.2⟩
  invFun t := (t.state,t.arrivals)
  left_inv _ := rfl
  right_inv _ := rfl

theorem path_total (k : Fin 3) (q : ℕ) (B : Flow) (b : Bool) (g : FirstState → ℚ)
    (n : ℚ) :
    ∑ t, pathBill k q B b g n t =
      exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) b := by
  rw [← Equiv.sum_comp pathEquiv (pathBill k q B b g n),Fintype.sum_prod_type]
  exact history_sum _ _ _ _ _

theorem path_difference {k : Fin 3} {q e : ℕ} {B : Flow}
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (g : FirstState → ℚ) (n : ℚ) :
    ∑ t ∈ univ.filter (admissible k q e), pathBill k q B true g n t =
      exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) true -
      if e = 1 then 0 else exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) false := by
  rw [sum_filter]
  simp only [← bill_cut he up down, sum_sub_distrib]
  by_cases h : e = 1 <;> simp [h,path_total]

theorem row_difference {j : ℕ} (row : FirstRow j) (k : Fin 3) (q e : ℕ) :
    let levels := pack row.pre row.head row.tail
    row.cost k q e = exactMarked (firstMass k q) row.terminal row.normal levels true -
      if e = 1 then 0 else exactMarked (firstMass k q) row.terminal row.normal levels false := by
  by_cases h : e = 1 <;>
    simp only [FirstRow.cost,exactMarked,unpack,h,if_true,if_false,sub_zero,mul_sub,sum_sub_distrib]

attribute [local irreducible] Finset.univ

theorem fixed_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (row : FirstRow j) (B : Flow)
    (levels : (List.ofFn fun i => (B i).block) = pack row.pre row.head row.tail)
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q B true row.terminal row.normal t) :
    FirstCover.value P k e j b ≤ row.cost k q e := by
  rw [split_value,row_difference,← levels,← path_difference he up down]
  exact sum_le_sum fun t ht => contact t (mem_filter.mp ht).2

#print axioms path_difference
#print axioms fixed_contact
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
