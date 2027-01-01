import Uniform2752InteriorJointRunPins
import Uniform2752InteriorHistoryTape

/-! JointBlockNames2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ)

abbrev BlockNames := ↥(centersAt k a r t) ⊕ (Σ i : Fin 4, ↥(arrive k a r (t+i.val)))

def blockLabel : BlockNames k a r t → Fin q
  | .inl l => l.val
  | .inr p => p.2.val

theorem blockInjective : Function.Injective (blockLabel k a r t) := by
  have diff (l : ↥(centersAt k a r t)) (i : Fin 4) (x : ↥(arrive k a r (t+i.val))) :
      l.val ≠ x.val := by
    intro eq
    exact disjoint_left.mp (fresh k a r t i.val (by omega))
      (mem_union_left _ l.property) (eq.symm ▸ x.property)
  have apart (i j : Fin 4) (x : ↥(arrive k a r (t+i.val))) (y : ↥(arrive k a r (t+j.val)))
      (lt : i.val < j.val) : x.val ≠ y.val := by
    intro eq
    have old : x.val ∈ arrivals k a r t j.val :=
      mem_biUnion.mpr ⟨i.val,mem_range.mpr lt,x.property⟩
    exact disjoint_left.mp (fresh k a r t j.val (by omega))
      (mem_union_right _ old) (eq.symm ▸ y.property)
  rintro (l|⟨i,x⟩) (m|⟨j,y⟩) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (diff l j y eq).elim
  · exact (diff m i x eq.symm).elim
  · rcases lt_trichotomy i.val j.val with h|h|h
    · exact (apart i j x y h eq).elim
    · have e := Fin.ext h
      subst j
      have e : x = y := Subtype.ext eq
      rw [e]
    · exact (apart j i y x h eq.symm).elim

theorem blockRange (l : Fin q) :
    l ∈ Set.range (blockLabel k a r t) ↔ l ∈ centersAt k a r t ∪ arrivals k a r t 4 := by
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with u|⟨i,u⟩
    · exact mem_union_left _ u.property
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i.val,mem_range.mpr i.isLt,u.property⟩)
  intro mem
  rcases mem_union.mp mem with h|h
  · exact ⟨.inl ⟨l,h⟩,rfl⟩
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
  exact ⟨.inr ⟨⟨i,mem_range.mp hi⟩,⟨l,e⟩⟩,rfl⟩

theorem insideBlock (d : ℕ) (small : d ≤ 4) (l : Fin q) :
    l ∈ centersAt k a r (t+d) ↔
      l ∈ centersAt k a r t ∪ arrivals k a r t d ∧ l ∉ exits k a r t d := by
  obtain ⟨e,dis,_⟩ := balance k a r t d (by omega)
  rw [e,mem_union]
  exact ⟨fun h => ⟨Or.inr h,fun x => disjoint_left.mp dis x h⟩,
    fun h => h.1.resolve_left h.2⟩

theorem blockAverage (test : ∀ i : Fin 11, Digit i → (BlockNames k a r (4*i.val) → Digit i) → ℚ) :
    avg (fun h : Fin q → Vector11 => avg (fun w : Vector11 =>
      ∏ i, test i (w i) (fun x => h (blockLabel k a r (4*i.val) x) i))) =
    ∏ i, avg (fun v : BlockNames k a r (4*i.val) → Digit i => avg (fun w => test i w v)) :=
  vector_law (T := fun i => BlockNames k a r (4*i.val))
    (fun i => blockLabel k a r (4*i.val)) (fun i => blockInjective k a r (4*i.val)) test

#print axioms blockInjective
#print axioms blockRange
#print axioms insideBlock
#print axioms blockAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
