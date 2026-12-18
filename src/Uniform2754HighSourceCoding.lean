import Uniform2754HighSourceMenu
import Alias29CoverSteps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

def keys {m : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin m)) : List (Fin n) :=
  if e : S.card=m then
    List.ofFn (fun i => ((S.equivFinOfCardEq e).symm (σ i)).val)
  else []

theorem encodeKeys {m : ℕ} (L : List (Fin n)) (S : Finset (Fin n)) (len : m=L.length)
    (cover : ∀ a, a ∈ L ↔ a ∈ S) (size : S.card=L.length) :
    ∃ σ : Equiv.Perm (Fin m), keys S σ=L := by
  subst m
  let u : Fin L.length → S := fun j => ⟨L.get j,(cover _).mp (List.get_mem _ j)⟩
  have onto : Function.Surjective u := by
    intro a
    obtain ⟨i,e⟩ := List.mem_iff_get.mp ((cover _).mpr a.2)
    exact ⟨i,Subtype.ext e⟩
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_surjective_and_card u).mpr
    ⟨onto,by simp [size]⟩)
  let c := S.equivFinOfCardEq size
  refine ⟨v.trans c,?_⟩
  rw [keys,dif_pos size]
  refine Eq.trans ?_ (List.ofFn_get L)
  apply congrArg List.ofFn
  funext j
  change (c.symm (c (u j))).val=L.get j
  rw [Equiv.symm_apply_apply]

theorem uniqueMarks {ys : List (Cover.Mark (Fin n))}
    (shape : xs.map Cover.forget=ys.map Cover.forget)
    (key : xs.map Cover.Mark.key=ys.map Cover.Mark.key) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using shape.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at key
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at shape key
      have t := ih shape.2 key.2
      cases x;cases y
      simp [Cover.forget] at shape key
      simp_all

theorem menuCode (e : Cover.Complete f p t h xs) (hh : h≤11)
    (short : h≤10 ∨ xs.length≤11) :
    xs.map Cover.forget ∈ Cover.routes h (min h (xs.length-1)) xs.length (-1) 0 ∧
    owners xs ∈ (univ : Finset (Fin n)).powersetCard xs.length ∧
    ∃ σ : Equiv.Perm (Fin xs.length), keys (owners xs) σ=xs.map Cover.Mark.key := by
  have empty : repeatedSet xs=∅ := by
    apply eq_empty_of_forall_notMem
    intro a q
    obtain ⟨_,z,d,_⟩ := returnInfo e hh a (mem_filter.mp q).2
    omega
  have size : (owners xs).card=xs.length := by
    have q := census e hh
    rw [empty,card_empty,add_zero] at q
    exact q.symm
  refine ⟨Cover.enumerated e hh,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  exact encodeKeys (xs.map Cover.Mark.key) (owners xs) (by simp)
    (fun a => by simp [owners]) (by simp [size])
#print axioms menuCode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
