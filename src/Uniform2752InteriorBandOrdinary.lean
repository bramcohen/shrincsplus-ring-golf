import Mathlib

/-! Combine direct and outer singleton prices with the marker
family for an ordinary root. A nonempty outgoing prescription
can use at most one of these three alternatives. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} {D O : X} {S J : Finset X} {M F : Finset (Finset X)}
  {w : Finset X → ℚ} {H : ℚ} {a : X → ℚ}

theorem ordinary (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (casesM : ∀ m ∈ M, m = {D} ∨ m = {O} ∨ m ∈ F)
    (pool : ∀ m ∈ F, m ⊆ S)
    (w0 : ∀ m, 0 ≤ w m) (a0 : ∀ x, 0 ≤ a x) (h0 : 0 ≤ H)
    (plain : w {D} + w {O} + ∑ m ∈ F, w m ≤ H)
    (direct : w {D} ≤ H * a D) (outer : w {O} ≤ H * a O)
    (marked : ∀ J ⊆ S, J.Nonempty →
      ∑ m ∈ F.filter (fun m => J ⊆ m), w m ≤ H * ∏ x ∈ J, a x)
    (J : Finset X) :
    ∑ m ∈ M.filter (fun m => J ⊆ m), w m ≤ H * ∏ x ∈ J, a x := by
  have upper (U : Finset (Finset X))
      (sub : ∀ m ∈ M, J ⊆ m → m ∈ U) :
      ∑ m ∈ M.filter (fun m => J ⊆ m), w m ≤ ∑ m ∈ U, w m :=
    sum_le_sum_of_subset_of_nonneg (fun m hm =>
      sub m (mem_filter.mp hm).1 (mem_filter.mp hm).2) (fun m _ _ => w0 m)
  rcases eq_empty_or_nonempty J with rfl | ne
  · have noO : {O} ∉ F := fun h => ho (pool _ h (mem_singleton_self _))
    have noD : {D} ∉ insert {O} F := by
      intro h
      rcases mem_insert.mp h with h|h
      · exact distinct (singleton_injective h)
      exact hd (pool _ h (mem_singleton_self _))
    refine (upper (insert {D} (insert {O} F)) (fun m hm _ =>
      mem_insert.mpr ((casesM m hm).imp_right mem_insert.mpr))).trans ?_
    rw [sum_insert noD,sum_insert noO,prod_empty,mul_one,← add_assoc]
    exact plain
  have one {x : X} (h : J ⊆ {x}) : J = {x} := by
    obtain ⟨y,hy⟩ := ne
    obtain rfl := mem_singleton.mp (h hy)
    exact Subset.antisymm h (singleton_subset_iff.mpr hy)
  by_cases d : J ⊆ {D}
  · refine (upper {{D}} ?_).trans ?_
    · intro m hm hj
      rcases casesM m hm with e|e|f
      · exact mem_singleton.mpr e
      · rw [e,one d] at hj
        exact (distinct (mem_singleton.mp (hj (mem_singleton_self _)))).elim
      rw [one d] at hj
      exact (hd (pool m f (hj (mem_singleton_self _)))).elim
    rw [sum_singleton,one d,prod_singleton]
    exact direct
  by_cases o : J ⊆ {O}
  · refine (upper {{O}} ?_).trans ?_
    · intro m hm hj
      rcases casesM m hm with rfl|e|f
      · exact (d hj).elim
      · exact mem_singleton.mpr e
      rw [one o] at hj
      exact (ho (pool m f (hj (mem_singleton_self _)))).elim
    rw [sum_singleton,one o,prod_singleton]
    exact outer
  have onlyF (m) (hm : m ∈ M) (hj : J ⊆ m) : m ∈ F := by
    rcases casesM m hm with rfl|rfl|f
    · exact (d hj).elim
    · exact (o hj).elim
    exact f
  by_cases js : J ⊆ S
  · exact (upper _ (fun m hm hj => mem_filter.mpr ⟨onlyF m hm hj,hj⟩)).trans (marked J js ne)
  refine (upper ∅ (fun m hm hj => (js (hj.trans (pool m (onlyF m hm hj)))).elim)).trans ?_
  rw [sum_empty]
  exact mul_nonneg h0 (prod_nonneg fun x _ => a0 x)

#print axioms ordinary
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
