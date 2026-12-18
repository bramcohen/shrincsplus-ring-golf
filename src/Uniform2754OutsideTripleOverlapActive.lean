import Uniform2754OutsideTripleOwnerMulti
import Uniform2754OutsideTripleOwnerWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
open Paths Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 21000

def target : Vector11 := fun i =>
  ⟨if i.val=1 then 4 else if i.val=2 then 19 else 0,by unfold radix; split_ifs <;> omega⟩
def low : Vector11 := fun i => ⟨0,(limits i.val).1⟩
def rank (v : Vector11) := splitRanks.symm (v,0)
def r : Ticket := ((0,2592),rank target)
def sample : Bucket 7 := ![((8,0),0),((8,64),0),((8,32),0),((0,2081),0),
  ((0,3105),0),((0,2593),0),((0,2592),rank low)]

theorem digitsR : Event.digits r = Paths.ordinary target := by
  unfold Event.digits r rank
  rw [Equiv.apply_symm_apply]
theorem digitsL : Event.digits (sample 6) = Paths.ordinary low := by
  change Paths.ordinary (splitRanks (splitRanks.symm (low,0))).1 = Paths.ordinary low
  rw [Equiv.apply_symm_apply]

theorem loses : Event.digits (sample 6) 5 < Event.digits r 5 ∧
    Event.digits (sample 6) 9 < Event.digits r 9 := by
  rw [digitsR,digitsL]
  decide +kernel

theorem rest : ∀ t : Fin 44,t.val≠5 → t.val≠9 → Event.digits r t.val ≤ Event.digits (sample 6) t.val := by
  rw [digitsR,digitsL]
  decide +kernel

def D : Traffic 7 where
  times i := if i=5 then {11} else ∅
  limit := by intro i j h; split at h <;> simp_all
  single := by
    intro j
    apply card_le_one.mpr
    intro i hi l hl
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hl).2
    split at a <;> split at b <;> simp_all
  starts _ := ∅
  centers _ := ∅
  startsLt := by simp
  centersLe := by simp
  trace := by simp

theorem clear : D.occupied 9 = ∅ := by
  ext i
  simp [occupied,D]
  split <;> simp

theorem paid : D.along 0 r sample := by
  have paid : DirectBy 0 11 r (sample 5) := Or.inl (by decide +kernel)
  have off : (Event.path 0 (sample 5)).site 11 ≠ (Event.path 0 r).site 11 := by decide +kernel
  have who (i) (j) (h : j∈D.times i) : i=5 ∧ j=11 := by
    by_cases e : i=5 <;> simp_all [D]
  refine ⟨⟨?_,by simp [D],by simp [D]⟩,?_⟩
  · intro i j h
    obtain ⟨rfl,rfl⟩ := who i j h
    exact Or.inl (byUsed paid off)
  intro i j h
  obtain ⟨rfl,rfl⟩ := who i j h
  exact paid

theorem forced (a : Bucket 7) (h : D.along 0 r a) : At 0 9 r (1,2) (a 5) := by
  have mem : 11 ∈ D.times 5 := by simp [D]
  have u := (h.1.visit 5 11 mem).resolve_right (by simp [D])
  let p := Event.path 0 (a 5)
  have off : p.site 11 ≠ 34 := by
    have z : (Event.path 0 r).site 11 = 34 := by decide +kernel
    rw [←z]
    exact u.1
  have child : ∃ b : Bool, Alias29.step (p.site 11) b = 68 := by
    have eq : Sibling (Event.path 0 r) 11 = 68 := by decide +kernel
    rcases h.2 5 11 mem with vis|⟨sent,_⟩
    · rw [←eq]
      exact ⟨p.dir 11,(p.follows 11).symm.trans vis⟩
    exact ⟨_,sent.trans eq⟩
  obtain ⟨b,eq⟩ := child
  have z : p.site 11 = 1058 := by
    have lt := (p.site 11).isLt
    cases b <;> simp [Fin.ext_iff,Alias29.step] at off eq ⊢ <;> omega
  refine ⟨by decide,by decide,?_⟩
  change (firstFrame 0 r 9).atSite 1 (p.site 11) 1026
  rw [z]
  unfold FrameOf.atSite Geometry.same Geometry.orient
  decide +kernel

private theorem posSum {X : Type} [Fintype X] (f : X → ℚ) (nn : ∀ x, 0 ≤ f x)
    (x : X) (p : 0 < f x) : 0 < ∑ y, f y :=
  p.trans_le (single_le_sum (fun y _ => nn y) (mem_univ _))

set_option linter.constructorNameAsVariable false in
theorem obstruction (q : ℚ) (lt : q<1) :
    ¬ Repair.Local 0 9 r (D.weight 0 r) 5 (1,2) q := by
  intro cap
  let f := fun x => D.weight 0 r (update sample 5 x)
  have pos : 0 < ∑ x,f x := by
    refine posSum f (fun _ => indNN _) (sample 5) ?_
    simp [f,weight,Masks.ind,paid]
  have h := cap sample
  have eq (x) : (if At 0 9 r (1,2) x then D.weight 0 r (update sample 5 x) else 0) = f x := by
    by_cases e : D.along 0 r (update sample 5 x)
    · have z := forced _ e
      rw [update_self] at z
      exact if_pos z
    simp [f,weight,Masks.ind,e]
  simp_rw [eq] at h
  exact (not_le_of_gt (mul_lt_of_lt_one_left pos lt)) h

#print axioms clear
#print axioms paid
#print axioms rest
#print axioms forced
#print axioms obstruction
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
