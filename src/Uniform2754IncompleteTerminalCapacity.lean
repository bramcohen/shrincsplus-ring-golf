import Uniform2754IncompleteTerminalLists
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial
namespace Lists
variable (L : Lists B k r b s)

def rows : Partial.Rows (Fin n) := fun j => L.row (36+j.val)

theorem keys (lo : 36 ≤ B) :
    Function.Injective (fun x : Slot L.rows => (item L.rows x).key) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have m := List.get_mem (L.row (36+i.val)) x
  have v := List.get_mem (L.row (36+j.val)) y
  have hi := (L.support _ _ m).2
  have hj := (L.support _ _ v).2
  have a := L.present _ hi
  have b' := L.present _ hj
  have e : i = j := by
    have u := outsideRepair (lo.trans hi.1) hi.2.1 a m
    have w := outsideRepair (lo.trans hj.1) hj.2.1 b' v
    change ((L.row (36+i.val)).get x).key = ((L.row (36+j.val)).get y).key at eq
    rw [eq] at u
    have z := EndWord.outerUnique u w
    apply Fin.ext
    omega
  subst j
  exact congrArg (Sigma.mk i) (keyUnique (lo.trans hi.1) a
    (a₁:=x) (a₂:=y) eq)

def keySet := univ.image (fun x : Slot L.rows => (item L.rows x).key)

theorem memKeys (lo : 36 ≤ B) {i : Fin n} : i ∈ L.keySet ↔ L.marks i := by
  constructor
  · intro v
    obtain ⟨⟨j,x⟩,_,rfl⟩ := mem_image.mp v
    exact ⟨36+j.val,_,List.get_mem (L.row (36+j.val)) x,rfl⟩
  rintro ⟨j,m,hm,rfl⟩
  have a := (L.support j m hm).2
  obtain ⟨z,l,rfl⟩ : ∃ z, z < 8 ∧ j = 36+z := ⟨j-36,by have := a.2.1;omega,by have := a.1;omega⟩
  obtain ⟨x,rfl⟩ := List.mem_iff_get.mp hm
  exact mem_image.mpr ⟨⟨⟨z,l⟩,x⟩,mem_univ _,rfl⟩

theorem keyCard (lo : 36 ≤ B) : L.keySet.card = ∑ j, (L.rows j).length := by
  rw [keySet,card_image_of_injective _ (L.keys lo),card_univ]
  simp [Slot,Fintype.card_sigma]

theorem partition (lo : 36 ≤ B) (stop : B < 44) (ok : needed B k r b s) (u : Finset (Fin n)) :
    (s ∩ u).card =
      ((s ∩ u).filter (fun i => ordinary B k r (b i))).card +
      ((s ∩ u).filter (fun i => fresh k r (b i))).card + (L.keySet ∩ u).card := by
  let A := (s ∩ u).filter (fun i => ordinary B k r (b i))
  let G := (s ∩ u).filter (fun i => fresh k r (b i))
  have dis : Disjoint A G := disjoint_left.mpr fun _ a g =>
    freshQuietAt lo (mem_filter.mp g).2 (mem_filter.mp a).2
  have off : Disjoint (A ∪ G) (L.keySet ∩ u) := by
    refine disjoint_left.mpr fun i h w => ?_
    have z := L.separate lo ((L.memKeys lo).mp (mem_inter.mp w).1)
    exact (mem_union.mp h).elim (fun a => z.1 (mem_filter.mp a).2) (fun g => z.2 (mem_filter.mp g).2)
  have eq : s ∩ u = A ∪ G ∪ (L.keySet ∩ u) := by
    ext i
    have z : L.marks i → i ∈ s := by
      rintro ⟨j,m,hm,rfl⟩
      exact (L.support j m hm).1
    have d := fun h : i ∈ s => L.exhaust stop ok h
    simp only [A,G,mem_union,mem_inter,mem_filter,L.memKeys lo]
    tauto
  exact (congrArg Finset.card eq).trans ((card_union_of_disjoint off).trans
    (congrArg (fun n => n + (L.keySet ∩ u).card) (card_union_of_disjoint dis)))

#print axioms partition
end Lists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
