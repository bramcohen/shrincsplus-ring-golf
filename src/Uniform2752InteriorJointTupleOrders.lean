import Uniform2752InteriorJointMarginal

/-! JointTupleOrders2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {A I : Type} [Fintype A] [DecidableEq A] {n : ℕ}

abbrev Listing (E : Finset A) := Fin E.card ≃ E

def listTuple (E : Finset A) (h : E.card ≤ n) (e : Listing E) : InjTuple n A :=
  ⟨⟨E.card,by omega⟩,⟨fun i => (e i).1,fun _ _ eq => e.injective (Subtype.ext eq)⟩⟩

theorem listTupleInj (E : Finset A) (h : E.card ≤ n) :
    Function.Injective (listTuple E h) := by
  intro e e' eq
  simp only [listTuple,Sigma.mk.injEq,heq_eq_eq,true_and] at eq
  refine Equiv.ext fun i => Subtype.ext ?_
  simpa using congrArg (fun f => f.1 i) eq

theorem listTupleCover (E : Finset A) (h : E.card ≤ n) (x : InjTuple n A)
    (nz : orderMass E x ≠ 0) : ∃ e, listTuple E h e = x := by
  rcases x with ⟨⟨j,hj⟩,p⟩
  unfold orderMass at nz
  split at nz
  · rename_i test
    obtain ⟨len,mem⟩ := test
    change j = E.card at len
    subst j
    let lift : Fin E.card → E := fun i => ⟨p.1 i,mem i⟩
    have bij : Function.Bijective lift :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ eq => p.2 (congrArg Subtype.val eq),by simp⟩
    exact ⟨Equiv.ofBijective lift bij,rfl⟩
  · exact (nz rfl).elim

theorem listTupleMass (E : Finset A) (h : E.card ≤ n) (e : Listing E) :
    orderMass E (listTuple E h e) = 1 / (E.card.factorial : ℚ) := by
  unfold orderMass
  rw [if_pos ⟨rfl,fun i => (e i).2⟩]

theorem tupleOrders [Fintype I] (E : I → Finset A) (h : ∀ i, (E i).card ≤ n)
    (H : (I → InjTuple n A) → ℚ) :
    (∑ x, (∏ i, orderMass (E i) (x i)) * H x) =
      (∑ p : ∀ i, Listing (E i), H (fun i => listTuple (E i) (h i) (p i))) /
        ∏ i, ((E i).card.factorial : ℚ) := by
  let enc : (∀ i, Listing (E i)) → I → InjTuple n A :=
    fun p i => listTuple (E i) (h i) (p i)
  have inj : Function.Injective enc := fun _ _ eq =>
    funext fun i => listTupleInj (E i) (h i) (congrFun eq i)
  rw [← sum_subset (subset_univ (univ.image enc)) (f := fun x =>
    (∏ i, orderMass (E i) (x i)) * H x) (by
      intro x _ miss
      suffices z : (∏ i, orderMass (E i) (x i)) = 0 by rw [z,zero_mul]
      by_contra nz
      have each (i : I) := listTupleCover (E i) (h i) (x i)
        (fun eq => nz (prod_eq_zero (mem_univ i) eq))
      choose p hp using each
      exact miss (mem_image.mpr ⟨p,mem_univ _,funext hp⟩)),
    sum_image inj.injOn,sum_div]
  exact sum_congr rfl fun p _ => by
    simp only [enc,listTupleMass,prod_div_distrib,prod_const_one]
    rw [one_div,div_eq_mul_inv,mul_comm]

#print axioms listTupleInj
#print axioms listTupleCover
#print axioms listTupleMass
#print axioms tupleOrders
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
