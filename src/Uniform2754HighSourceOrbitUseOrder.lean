import Uniform2754HighSourceOrbitLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

def permutations (m : ℕ) : Equiv.Perm (Fin m) ≃ Fin m.factorial :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_perm,Fintype.card_fin])
def numbering {I : Type} (S : Finset I) {m : ℕ} (r : Fin m.factorial) :=
  if h : S.card=m then
    List.ofFn (fun i => ((S.equivFinOfCardEq h).symm ((permutations m).symm r i)).val)
  else []

theorem numberingAll {I : Type} [DecidableEq I] (xs : List I) (h : xs.Nodup)
    {m : ℕ} (sz : m=xs.length) :
    ∃ r : Fin m.factorial,numbering xs.toFinset r=xs := by
  subst m
  have size := List.toFinset_card_of_nodup h
  let u : Fin xs.length → ↥xs.toFinset := fun j => ⟨xs.get j,by simp⟩
  have onto : Function.Surjective u := by
    intro x
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp x.property)
    exact ⟨i,Subtype.ext e⟩
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_surjective_and_card u).mpr
    ⟨onto,by rw [Fintype.card_fin,Fintype.card_coe,size]⟩)
  let c := xs.toFinset.equivFinOfCardEq size
  refine ⟨permutations xs.length (v.trans c),?_⟩
  rw [numbering,dif_pos size,Equiv.symm_apply_apply]
  refine Eq.trans ?_ (List.ofFn_get xs)
  apply congrArg List.ofFn
  funext j
  change (c.symm (c (u j))).val=xs.get j
  rw [Equiv.symm_apply_apply]

abbrev Pool (p : Census) := Fin p.b ⊕ Fin p.c ⊕ Fin p.d
variable (w : Rolling.Block) (p : Census)
def useOrder (x : LaneTag w p) : List (Pool p) :=
  let b := x.2.2.2
  numbering (b.1.val.disjSum (b.2.1.val.disjSum b.2.2.1.val)) b.2.2.2.1

theorem selectRoles (xs : List (Pool p)) (h : xs.Nodup) (D : Finset (Fin w.departures))
    (sz : D.card=xs.length-w.returns) :
    ∃ x : LaneTag w p,useOrder w p x=xs ∧ x.2.2.2.2.2.2.2.val=D := by
  let X := xs.toFinset
  let B := univ.filter (fun i : Fin p.b => Sum.inl i ∈ X)
  let C := univ.filter (fun i : Fin p.c => Sum.inr (Sum.inl i) ∈ X)
  let D' := univ.filter (fun i : Fin p.d => Sum.inr (Sum.inr i) ∈ X)
  have eq : B.disjSum (C.disjSum D')=X := by
    ext a
    rcases a with i|j|l <;> simp [B,C,D']
  have m : B.card+(C.card+D'.card)=xs.length := by
    rw [←card_disjSum,←card_disjSum,eq]
    exact List.toFinset_card_of_nodup h
  have bound {n : ℕ} (S : Finset (Fin n)) : S.card<n+1 := by
    simpa using Nat.lt_succ_of_le (card_le_univ S)
  obtain ⟨r,e⟩ := numberingAll xs h m
  refine ⟨⟨⟨B.card,bound B⟩,⟨C.card,bound C⟩,⟨D'.card,bound D'⟩,
    ⟨B,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨C,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    ⟨D',mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    r,⟨D,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩⟩,?_,rfl⟩
  · dsimp only
    rw [m,sz]
  dsimp only [useOrder]
  rw [eq]
  exact e
#print axioms selectRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
