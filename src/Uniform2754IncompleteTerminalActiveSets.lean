import Uniform2754IncompleteTerminalActiveMask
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {s : Finset (Fin n)} {x : Fin n → Choice}

def prior (s : Finset (Fin n)) (x : Fin n → Choice) (paid : Bool) :=
  s.filter fun i => paid = false ∧ starts (x i).1 = true

def added (s : Finset (Fin n)) (x : Fin n → Choice) (paid : Bool) :=
  active s x \ prior s x paid

theorem priorSub (s : Finset (Fin n)) (x : Fin n → Choice) (paid : Bool) :
    prior s x paid ⊆ active s x := by
  intro i hi
  obtain ⟨m,_,a⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  intro e
  rw [e] at a
  contradiction

theorem activeDecomp (s : Finset (Fin n)) (x : Fin n → Choice) (paid : Bool) :
    prior s x paid ∪ added s x paid = active s x ∧
    Disjoint (prior s x paid) (added s x paid) :=
  ⟨union_sdiff_of_subset (priorSub s x paid),disjoint_sdiff⟩

theorem enterMenu {v : Run} {paid : Bool} (h : v.valid) (a : v ≠ .dark)
    (p : ¬ (paid = false ∧ starts v = true)) : v ∈ incomingSet paid := by
  cases v with
  | dark => contradiction
  | initial d =>
    have eq : paid = true := by cases paid <;> simp_all [starts]
    rw [incomingSet,if_pos eq]
    exact mem_union_left _ (mem_image.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩)
  | joins i d =>
    change i < d ∧ d ≤ 4 at h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
        ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),h.1⟩,rfl⟩))⟩)
  | visit i =>
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr h,mem_insert_self ..⟩)
  | send i =>
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr h,
      mem_insert_of_mem (mem_insert_self ..)⟩)

theorem activeLegal (paid : Bool) (valid : ∀ i ∈ s, (x i).1.valid ∧ (x i).2 < 16) :
    legal (prior s x paid) (added s x paid) paid x := by
  constructor
  · intro i hi
    obtain ⟨m,_,a⟩ := mem_filter.mp hi
    obtain ⟨v,l⟩ := valid i m
    refine mem_product.mpr ⟨?_,mem_range.mpr l⟩
    cases e : (x i).1 <;> rw [e] at a v <;> try contradiction
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le v),rfl⟩
  intro i hi
  obtain ⟨z,no⟩ := mem_sdiff.mp hi
  obtain ⟨m,a⟩ := mem_filter.mp z
  obtain ⟨v,l⟩ := valid i m
  exact mem_product.mpr ⟨enterMenu v a (fun p => no (mem_filter.mpr ⟨m,p⟩)),mem_range.mpr l⟩

#print axioms activeDecomp
#print axioms activeLegal
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
