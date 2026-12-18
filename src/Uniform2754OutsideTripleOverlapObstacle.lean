import Uniform2754OutsideTripleOwnerMulti
import Uniform2754OutsideTripleOwnerWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Obstacle
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 21000

def r : Ticket := ((0,160),0)
def sample : Bucket 3 := ![((8,0),0),((8,64),0),((8,160),0)]

def D : Traffic 3 where
  times i := if i=2 then {7} else ∅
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

theorem clear : D.occupied 5 = ∅ := by
  ext i
  simp [occupied,D]
  split <;> simp

theorem paid : D.along 0 r sample := by
  have paid : DirectBy 0 7 r (sample 2) := Or.inl (by decide +kernel)
  have off : (Event.path 0 (sample 2)).site 7 ≠ (Event.path 0 r).site 7 := by decide +kernel
  have who (i) (j) (h : j∈D.times i) : i=2 ∧ j=7 := by
    by_cases e : i=2 <;> simp_all [D]
  refine ⟨⟨?_,by simp [D],by simp [D]⟩,?_⟩
  · intro i j h
    obtain ⟨rfl,rfl⟩ := who i j h
    exact Or.inl (byUsed paid off)
  intro i j h
  obtain ⟨rfl,rfl⟩ := who i j h
  exact paid

theorem actual : repair 5 0 3 sample r ∧
    ¬Immediate (Event.tapes 0 sample) (Event.path 0 r) 5 := by
  have site : Sibling (Event.path 0 r) 5 = 0 := by decide +kernel
  have here : ∀ b c : Bool, ∃ i : Fin 3, Pair ((Event.tapes 0 sample).pos i 7)
      (Alias29.step (Alias29.step 0 b) c) := by
    intro b c
    cases b <;> cases c
    · exact ⟨0,Or.inr (by decide +kernel)⟩
    · exact ⟨1,Or.inl (by decide +kernel)⟩
    · exact ⟨1,Or.inr (by decide +kernel)⟩
    exact ⟨2,Or.inl (by decide +kernel)⟩
  refine ⟨⟨Or.inl ?_,?_⟩,?_⟩
  · rw [site]
    change Joined (Event.tapes 0 sample) (39+1) 6 0
    intro b
    left
    change Joined (Event.tapes 0 sample) (38+1) 7 (Alias29.step 0 b)
    intro c
    obtain ⟨i,h⟩ := here b c
    exact joinedPair _ 38 h
  · rw [witnessIff]
    rintro ⟨i,p⟩
    have no : ¬DirectBy 0 5 r (sample i) := by
      unfold DirectBy
      fin_cases i <;> decide +kernel
    exact no p
  intro imm
  obtain ⟨i,p⟩ := imm false
  rw [site] at p
  have no : ¬Pair ((Event.tapes 0 sample).pos i 6) (Alias29.step 0 false) := by
    unfold Pair
    fin_cases i <;> decide +kernel
  exact no p

theorem forced (a : Bucket 3) (h : D.along 0 r a) : At 0 5 r (1,2) (a 2) := by
  have mem : 7 ∈ D.times 2 := by simp [D]
  have u := (h.1.visit 2 7 mem).resolve_right (by simp [D])
  let p := Event.path 0 (a 2)
  have off : p.site 7 ≠ 2 := by
    have z : (Event.path 0 r).site 7 = 2 := by decide +kernel
    rw [←z]
    exact u.1
  have child : ∃ b : Bool, Alias29.step (p.site 7) b = 4 := by
    have eq : Sibling (Event.path 0 r) 7 = 4 := by decide +kernel
    rcases h.2 2 7 mem with vis|⟨sent,_⟩
    · rw [←eq]
      exact ⟨p.dir 7,(p.follows 7).symm.trans vis⟩
    exact ⟨_,sent.trans eq⟩
  obtain ⟨b,eq⟩ := child
  have z : p.site 7 = 1026 := by
    have lt := (p.site 7).isLt
    cases b <;> simp [Fin.ext_iff,Alias29.step] at off eq ⊢ <;> omega
  refine ⟨by decide,by decide,?_⟩
  change (firstFrame 0 r 5).atSite 1 (p.site 7) 1026
  rw [z]
  unfold FrameOf.atSite Geometry.same Geometry.orient
  decide +kernel

private theorem posSum {X : Type} [Fintype X] (f : X → ℚ) (nn : ∀ x, 0 ≤ f x)
    (x : X) (p : 0 < f x) : 0 < ∑ y, f y :=
  p.trans_le (single_le_sum (fun y _ => nn y) (mem_univ _))

set_option linter.constructorNameAsVariable false in
theorem obstruction (q : ℚ) (lt : q<1) :
    ¬ Repair.Local 0 5 r (D.weight 0 r) 2 (1,2) q := by
  intro cap
  let f := fun x => D.weight 0 r (update sample 2 x)
  have pos : 0 < ∑ x,f x := by
    refine posSum f (fun _ => indNN _) (sample 2) ?_
    simp [f,weight,Masks.ind,paid]
  have h := cap sample
  have eq (x) : (if At 0 5 r (1,2) x then D.weight 0 r (update sample 2 x) else 0) = f x := by
    by_cases e : D.along 0 r (update sample 2 x)
    · have z := forced _ e
      rw [update_self] at z
      exact if_pos z
    simp [f,weight,Masks.ind,e]
  simp_rw [eq] at h
  exact (not_le_of_gt (mul_lt_of_lt_one_left pos lt)) h

#print axioms clear
#print axioms paid
#print axioms actual
#print axioms forced
#print axioms obstruction
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Obstacle
