import Uniform2754OutsideTripleOwnerTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000
variable {n : ℕ} {k : Fin 3} {r : Ticket}
variable (D : Traffic n)

def along (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  D.Live k r a ∧ ∀ i, ∀ j ∈ D.times i, DirectBy k j r (a i)

def weight (k : Fin 3) (r : Ticket) (a : Bucket n) := Masks.ind (D.along k r a)

theorem transfer {a b : Bucket n} (h : D.along k r a)
    (rank : ∀ i, (draw k (a i)).2 = (draw k (b i)).2)
    (path : ∀ i, ∀ j ∈ D.times i ∪ D.starts i, Bridge.Visit k j (a i) (b i))
    (site : ∀ i, ∀ j ∈ D.centers i, (Event.path k (a i)).site j = (Event.path k (b i)).site j) :
    D.along k r b := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j hj
    rcases h.1.visit i j hj with u|u
    · exact Or.inl (((path i j (mem_union_left _ hj)).used _ rfl rfl).mp u)
    exact Or.inr u
  · intro i j hj
    have v := path i j (mem_union_right _ hj)
    have z := h.1.land i j hj
    exact ⟨(v.used _ rfl rfl).mp z.1,v.2.2.symm.trans z.2⟩
  · intro i j hj
    exact (site i j hj).symm.trans (h.1.center i j hj)
  intro i j hj
  exact (byStable (path i j (mem_union_left _ hj)) (rank i)).mp (h.2 i j hj)

theorem preserving {a : Bucket n} {l : Fin n} {x y : Ticket}
    (h : D.along k r (update a l x))
    (rank : (draw k x).2 = (draw k y).2)
    (path : ∀ j ∈ D.times l ∪ D.starts l, Bridge.Visit k j x y)
    (site : ∀ j ∈ D.centers l, (Event.path k x).site j = (Event.path k y).site j) :
    D.along k r (update a l y) := by
  apply D.transfer h
  · intro i
    by_cases e : i=l
    · subst i; simpa only [update_self] using rank
    rw [update_of_ne e,update_of_ne e]
  · intro i j hj
    by_cases e : i=l
    · subst i; simpa only [update_self] using path j hj
    rw [update_of_ne e,update_of_ne e]
    exact ⟨rfl,rfl,rfl⟩
  intro i j hj
  by_cases e : i=l
  · subst i; simpa only [update_self] using site j hj
  rw [update_of_ne e,update_of_ne e]

theorem supported (k : Fin 3) (r : Ticket) : D.Supported k r (D.weight k r) := by
  refine ⟨fun _ => indNN _,?_,?_⟩
  · intro a ha
    by_cases h : D.along k r a
    · exact h.1
    simp [weight,Masks.ind,h] at ha
  intro a l x y rank _ path site
  unfold weight
  apply congrArg Masks.ind
  apply propext
  exact ⟨fun h => D.preserving h rank path site, fun h => D.preserving h rank.symm
    (fun j hj => ⟨(path j hj).1.symm,(path j hj).2.1.symm,(path j hj).2.2.symm⟩)
    (fun j hj => (site j hj).symm)⟩

#print axioms supported
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
