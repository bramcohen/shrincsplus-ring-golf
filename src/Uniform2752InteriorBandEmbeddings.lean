import Uniform2752InteriorBandFiber

/-! Exact reindexing of residual assignments by injections between
arbitrary enumerations of the destinations and donors. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ : Type}
  {m K : Finset ι} {g : ι → Option ι} {k l : ℕ}

def Fixed.embed (hg : Fixed m K g) : K ↪ m where
  toFun y := ⟨((Option.ne_none_iff_exists'.mp ((hg.1 y).mpr y.property)).choose),
    hg.2.1 y _ (Option.ne_none_iff_exists'.mp ((hg.1 y).mpr y.property)).choose_spec⟩
  inj' := by
    intro y z e
    have eq := congrArg Subtype.val e
    exact Subtype.ext (hg.2.2 y z _
      (Option.ne_none_iff_exists'.mp ((hg.1 y).mpr y.property)).choose_spec
      ((Option.ne_none_iff_exists'.mp ((hg.1 z).mpr z.property)).choose_spec.trans
        (congrArg some eq.symm)))

theorem Fixed.spec (hg : Fixed m K g) (y : K) : g y = some (hg.embed y).val :=
  (Option.ne_none_iff_exists'.mp ((hg.1 y).mpr y.property)).choose_spec

theorem Fixed.card_le (hg : Fixed m K g) : K.card ≤ m.card := by
  simpa using Fintype.card_le_of_embedding hg.embed

variable [Fintype ι]

theorem residual_zero (M : Model ι ρ) (a : ι → ℚ) (e : m.card < K.card) :
    M.residual a m K = 0 := by
  have h : injections m K = ∅ := eq_empty_iff_forall_notMem.mpr fun _ f =>
    e.not_ge (Fixed.card_le (mem_filter.mp f).2)
  simp [residual,h]

theorem residual_eq (M : Model ι ρ) (a : ι → ℚ) (u : Fin l ≃ K) (v : Fin k ≃ m) :
    M.residual a m K = ∑ e : Fin l ↪ Fin k,
      ∏ j, M.reduced a (u j) (some (v (e j)).val) := by
  let f (e : Fin l ↪ Fin k) (y : ι) : Option ι :=
    if h : y ∈ K then some (v (e (u.symm ⟨y,h⟩))).val else none
  have named (e : Fin l ↪ Fin k) (j : Fin l) : f e (u j) = some (v (e j)).val := by
    simp [f,(u j).property]
  symm
  refine sum_bij (fun e _ => f e) ?_ ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro y
      by_cases hy : y ∈ K <;> simp [f,hy]
    · intro y x hx
      unfold f at hx
      split at hx
      · exact (Option.some.inj hx) ▸ (v _).property
      contradiction
    intro y z x hy hz
    unfold f at hy hz
    split at hy <;> split at hz <;> try contradiction
    exact congrArg Subtype.val (u.symm.injective (e.injective (v.injective
      (Subtype.ext (Option.some.inj (hy.trans hz.symm))))))
  · intro e _ e' _ h
    ext j
    have eq := congrFun h (u j)
    rw [named,named] at eq
    exact congrArg Fin.val (v.injective (Subtype.ext (Option.some.inj eq)))
  · intro g hg
    have h : Fixed m K g := (mem_filter.mp hg).2
    refine ⟨(u.toEmbedding.trans h.embed).trans v.symm.toEmbedding,mem_univ _,?_⟩
    funext y
    by_cases hy : y ∈ K
    · simpa [f,hy] using (h.spec ⟨y,hy⟩).symm
    simp [f,hy,not_ne_iff.mp (mt (h.1 y).mp hy)]
  intro e _
  rw [← prod_attach K]
  exact Fintype.prod_equiv u _ (fun y : K => M.reduced a y (f e y))
    (fun j => by rw [named])

#print axioms residual_zero
#print axioms residual_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
