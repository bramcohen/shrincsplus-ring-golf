import Uniform2752InteriorBandEndsProfile
import Uniform2752InteriorBandSmallEnds
import Uniform2752InteriorBandArcWalk

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false


theorem ends {S : Finset Arc} (valid : S ⊆ arcs) :
    Small.eta ((Ico (0:ℤ) 512).filter fun z => z.toNat / 4 ∉ covered S) =
      (if tag far S = 0 then 1 else 0) + (if tag near S = 0 then 1 else 0) := by
  have l : 0 ∈ covered S ↔ ∃ x ∈ S, far x := by
    rw [covered,mem_biUnion]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    obtain ⟨a,_,lt⟩ := edge x (valid hx)
    rw [cells,mem_Ico,a]
    omega
  have r : 127 ∈ covered S ↔ ∃ x ∈ S, near x := by
    rw [covered,mem_biUnion]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    obtain ⟨_,a,lt⟩ := edge x (valid hx)
    have up : hi x ≤ 128 := min_le_left _ _
    rw [cells,mem_Ico,a]
    omega
  norm_num [Small.eta,zero,l,r,show (511:ℤ).toNat / 4 = 127 by decide]

theorem kept (f : Arc → Prop) (side : f = far ∨ f = near) (S : Finset Arc) :
    tag f (retained S) = tag f S := by
  have eq : (retained S).filter f = S.filter f := by
    ext x
    simp only [retained,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro hi
    rcases side with rfl|rfl
    · exact hi.2.1.ne' h.2
    exact hi.2.2.ne h.2
  rw [tag,eq,tag]

def early (S : Finset Arc) : Fin 3 := S.inf fun x => ⟨min 2 x.1.val, by omega⟩

def col (S : Finset Arc) := 7 * (early S).val + tag near S

theorem early_iff (S : Finset Arc) (j : Fin 3) :
    j ≤ early S ↔ ∀ x ∈ S, j.val ≤ x.1.val := by
  rw [early,Finset.le_inf_iff]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  change j.val ≤ min 2 x.1.val ↔ _
  omega

theorem early_kept (S : Finset Arc) : early (retained S) = early S := by
  apply le_antisymm
  · rw [early_iff]
    intro x hx
    by_cases h : interior x
    · have := h.1
      omega
    exact (early_iff _ _).mp le_rfl x (mem_filter.mpr ⟨hx,h⟩)
  rw [early_iff]
  exact fun x hx => (early_iff S _).mp le_rfl x (mem_filter.mp hx).1

theorem col_kept (S : Finset Arc) : col (retained S) = col S := by
  rw [col,early_kept,kept near (Or.inr rfl),col]

theorem col_erase (S E : Finset Arc) (inside : ∀ x ∈ E, interior x) :
    col (S \ E) = col S := by
  rw [← col_kept (S \ E),preserve S inside,col_kept]

theorem tag_bound {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs) :
    tag near S < 7 := by
  by_cases h : ∃ x ∈ S, near x
  · obtain ⟨x,hx,a⟩ := h
    rw [present m valid (Or.inr rfl) hx a]
    omega
  rw [(zero _ _).mpr h]
  decide

theorem col_bound {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs) : col S < 21 := by
  unfold col
  have := tag_bound m valid
  omega

structure Key where
  m : ℕ
  g : ℕ
  a : ℕ
  z : ℕ
  e : ℕ
  deriving DecidableEq

def profile (S : Finset Arc) : Key :=
  ⟨S.card,(missing S).card,tag far S,tag near S,(early S).val⟩

def baseKey (r k : ℕ) : Key := ⟨0,128-r,0,if r = 128 then k+1 else 0,2⟩

def push (r : ℕ) (x : Arc) (v : Key) : Key :=
  ⟨v.m+1,v.g+(lo x-r),if lo x = 0 then x.1.val+1 else 0,v.z,min v.e x.1.val⟩

def readKey (r k : ℕ) : List Arc → Key
  | [] => baseKey r k
  | x :: xs => push r x (readKey (hi x) x.1.val xs)

private theorem early_insert (x : Arc) (S : Finset Arc) :
    (early (insert x S)).val = min (early S).val x.1.val := by
  apply le_antisymm
  · have a := (early_iff (insert x S) _).mp le_rfl
    exact le_min (show early (insert x S) ≤ early S from
      (early_iff S _).mpr fun y hy => a y (mem_insert_of_mem hy)) (a x (mem_insert_self _ _))
  let j : Fin 3 := ⟨min (early S).val x.1.val,by omega⟩
  change j ≤ early (insert x S)
  apply (early_iff _ _).mpr
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact min_le_right _ _
  exact (min_le_left _ _).trans ((early_iff S _).mp le_rfl y hy)

theorem tag_insert (f : Arc → Prop) [DecidablePred f] (x : Arc) (S : Finset Arc)
    (fresh : x ∉ S) : tag f (insert x S) = (if f x then x.1.val+1 else 0) + tag f S := by
  simp only [tag,sum_filter]
  rw [sum_insert fresh]
  by_cases h : f x <;> simp [h]

theorem read_eq (xs : List Arc) (r k : ℕ) (valid : ∀ x ∈ xs, x ∈ arcs)
    (inc : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (prev : ∀ x ∈ xs, r < hi x) :
    readKey r k xs =
      ⟨xs.length,gapWalk r xs,tag far xs.toFinset,
        (if r = 128 then k+1 else 0) + tag near xs.toFinset,(early xs.toFinset).val⟩ := by
  induction xs generalizing r k with
  | nil => simp [readKey,baseKey,gapWalk,tag,early]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
    have fresh : x ∉ xs.toFinset := fun h => lt_irrefl _ (first x (List.mem_toFinset.mp h)).1
    have noLeft : tag far xs.toFinset = 0 := by
      apply (zero _ _).mpr
      rintro ⟨y,hy,fy⟩
      have h := List.mem_toFinset.mp hy
      have ly := (edge y (valid y (by simp [h]))).1.mp fy
      have := (first y h).1
      omega
    have hx := valid x (by simp)
    have lt := (prev x (by simp)).trans_le (limits x hx).2
    rw [readKey,ih _ _ (fun y hy => valid y (by simp [hy])) tail (fun y hy => (first y hy).2),
      List.toFinset_cons,tag_insert far x _ fresh,tag_insert near x _ fresh,early_insert]
    simp only [push,gapWalk,List.length_cons,if_neg lt.ne,noLeft,zero_add,
      (edge x hx).1,(edge x hx).2.1,add_comm]

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
