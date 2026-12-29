import Uniform2752InteriorBandFirstLists
import Uniform2752InteriorBandNumber

/-! A single deduction number per request. The large index can be
tagged by the large set alone, independently of its small lists. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)

def enumeration (S : Finset Arc) : ↥(a.fixed S) ≃ Fin (a.fixed S).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def localRank (S : Finset Arc) : ↥(a.fixed S) ≃ Fin (a.fixed S).card :=
  (a.enumeration S).trans
    (ByDate.order fun j => (x ((a.enumeration S).symm j)).1.val)

def rank (i : ι) : ℕ :=
  if h : ∃ S ∈ a.sets, i ∈ a.fixed S then
    (a.localRank h.choose ⟨i,h.choose_spec.2⟩).val
  else if ht : ∃ t, a.enc.tag t = i then ht.choose.2.1.val + ht.choose.2.2.val
  else 0

theorem ranked : a.enc.Ranked a.rank := by
  intro i m r
  have out : ¬∃ S ∈ a.sets, a.enc.tag (i,m,r) ∈ a.fixed S :=
    fun ⟨S,_,h⟩ => a.enc.fresh _ (a.sub S h)
  have tag : ∃ t, a.enc.tag t = a.enc.tag (i,m,r) := ⟨_,rfl⟩
  rw [rank,dif_neg out,dif_pos tag,a.enc.tag.injective tag.choose_spec]

def Separate : Prop :=
  ∀ S ∈ a.sets, ∀ T ∈ a.sets, ∀ i ∈ a.fixed S, i ∈ a.fixed T → S = T

variable {a} {S : Finset Arc}

theorem Separate.eq (sep : a.Separate) (hS : S ∈ a.sets) {i : ι} (hi : i ∈ a.fixed S) :
    a.rank i = (a.localRank S ⟨i,hi⟩).val := by
  have h : ∃ T ∈ a.sets, i ∈ a.fixed T := ⟨S,hS,hi⟩
  have e := sep _ h.choose_spec.1 S hS _ h.choose_spec.2 hi
  rw [rank,dif_pos h]
  subst S
  rfl

theorem Separate.fixed (sep : a.Separate) (hS : S ∈ a.sets) :
    Set.BijOn a.rank (a.fixed S) (range (a.fixed S).card) := by
  refine ⟨fun i hi => mem_range.mpr ?_,?_,?_⟩
  · rw [sep.eq hS hi]
    exact Fin.isLt _
  · intro i hi j hj e
    rw [sep.eq hS hi,sep.eq hS hj] at e
    exact congrArg Subtype.val ((a.localRank S).injective (Fin.ext e))
  intro j hj
  let v : Fin (a.fixed S).card := ⟨j,mem_range.mp hj⟩
  let i := (a.localRank S).symm v
  refine ⟨i.val,i.property,?_⟩
  rw [sep.eq hS i.property]
  exact congrArg Fin.val ((a.localRank S).apply_symm_apply v)

theorem Separate.sorted (sep : a.Separate) (hS : S ∈ a.sets) :
    ∀ i ∈ a.fixed S, ∀ j ∈ a.fixed S, (x i).1.val < (x j).1.val → a.rank i < a.rank j := by
  intro i hi j hj lt
  rw [sep.eq hS hi,sep.eq hS hj]
  exact ByDate.sorted (fun t => (x ((a.enumeration S).symm t)).1.val)
    (a.enumeration S ⟨i,hi⟩) (a.enumeration S ⟨j,hj⟩) (by simpa using lt)

#print axioms Separate.fixed
#print axioms Separate.sorted
#print axioms ranked
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
