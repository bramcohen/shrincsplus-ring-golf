import Uniform2752InteriorJointCodes

/-! JointOfferCarry2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
set_option autoImplicit false
set_option exponentiation.threshold 512
open Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
noncomputable section
theorem addedKey (Z : QChanges) (e d f : Nat) (v : QVec) :
    e ∈ (qaddChange Z d f v).map Prod.fst ↔ e ∈ Z.map Prod.fst ∨ e = d := by
  unfold qaddChange
  split
  · rename_i p hp
    have eq : (Z.map fun x => if x.1 == d then (x.1,x.2 ++ [(f,v)]) else x).map Prod.fst =
        Z.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      split <;> rfl
    rw [eq]
    have found := List.find?_some hp
    have hd : d ∈ Z.map Prod.fst := List.mem_map.mpr
      ⟨p,List.mem_of_find?_eq_some hp,beq_iff_eq.mp found⟩
    exact ⟨Or.inl,fun h => h.elim id (fun a => a.symm ▸ hd)⟩
  · simp

private theorem innerKeys (Z : QChanges) (e f : Nat) (xs : List (Nat × QVec)) :
    e ∈ (xs.foldl (fun z p => qaddChange z p.1 f p.2) Z).map Prod.fst ↔
      e ∈ Z.map Prod.fst ∨ e ∈ xs.map Prod.fst := by
  induction xs generalizing Z with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,addedKey,List.map_cons,List.mem_cons,or_assoc]

private theorem outerKeys (r : FlagStepFn) (st : QFlags × QChanges)
    (fs : List FlagIn) (e : Nat)
    (h : e ∈ st.2.map Prod.fst ∨ ∃ fi ∈ fs, e ∈ (r fi).2.map Prod.fst) :
    e ∈ (fs.foldl (appendFlag r) st).2.map Prod.fst := by
  induction fs generalizing st with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [appendFlag,innerKeys]
    rcases h with old | ⟨fi,hf,hd⟩
    · exact Or.inl (Or.inl old)
    rcases List.mem_cons.mp hf with rfl | tail
    · exact Or.inl (Or.inr hd)
    · exact Or.inr ⟨fi,tail,hd⟩
#print axioms addedKey

theorem blockOffer (den front : ℕ) (st : QFlags × QChanges) (B : BlockIn)
    (fi : FlagIn) (d : ℕ) (hf : fi ∈ B.flags) (hb : B.first = false)
    (hd : d ∈ st.2.map Prod.fst ∨ d ∈ fi.locals.map Prod.fst) :
    d ∈ (qblockStep den front st B).2.map Prod.fst := by
  refine outerKeys (flagResult den front st B) ([],[]) B.flags d (Or.inr ⟨fi,hf,?_⟩)
  simpa only [flagResult,qflagStep,hb,Bool.false_eq_true,if_false,
    List.map_map,List.map_append,Function.comp_def,List.mem_append] using hd

theorem offerBack (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b t d : ℕ)
    (bt : b ≤ t) (ht : t < 11)
    (flags : ∀ i, b ≤ i → i ≤ t, (matrixBlock c a i).first = false ∧
      ∃ fi ∈ (matrixBlock c a i).flags, i = t → d ∈ fi.locals.map Prod.fst) :
    d ∈ ((inputs k q c a).stateAt b).2.map Prod.fst := by
  have atB := atBlock k q c a (10-b) (by omega)
  rw [show 10-(10-b) = b by omega] at atB
  rw [Inputs.state_step _ (by omega : b < 11) atB]
  obtain ⟨first,fi,hf,here⟩ := flags b le_rfl bt
  apply blockOffer _ _ _ _ fi _ hf first
  by_cases last : b = t
  · exact Or.inr (here last)
  · exact Or.inl (offerBack k q c a (b+1) t d (by omega) ht
      (fun i hi h => flags i (by omega) h))
termination_by t-b
decreasing_by omega

theorem offers (p : Inputs) (b : ℕ) (fi : FlagIn) (d : ℕ) :
    d ∈ (alternatives p b fi).map Prod.fst ↔
      d = 0 ∨ d ∈ (p.stateAt (b+1)).2.map Prod.fst ∨ d ∈ fi.locals.map Prod.fst := by
  simp only [alternatives,changes,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,List.mem_cons,List.mem_append]
#print axioms blockOffer
#print axioms offerBack
#print axioms offers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
