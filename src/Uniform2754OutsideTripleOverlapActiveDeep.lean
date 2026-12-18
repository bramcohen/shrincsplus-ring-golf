import Uniform2754OutsideTripleOverlapActive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
open Paths Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 21000

theorem firstRepair : repair 5 0 7 sample r ∧
    ¬Immediate (Event.tapes 0 sample) (Event.path 0 r) 5 := by
  have site : Sibling (Event.path 0 r) 5 = 0 := by decide +kernel
  have here : ∀ b c : Bool, ∃ i : Fin 7, Pair ((Event.tapes 0 sample).pos i 7)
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
      by_cases e : i=6
      · subst i
        exact not_or.mpr ⟨by decide +kernel,fun h => loses.1.not_ge h.2⟩
      unfold DirectBy
      fin_cases i <;> first | contradiction | decide +kernel
    exact no p
  intro imm
  obtain ⟨i,p⟩ := imm false
  rw [site] at p
  have no : ¬Pair ((Event.tapes 0 sample).pos i 6) (Alias29.step 0 false) := by
    unfold Pair
    fin_cases i <;> decide +kernel
  exact no p

theorem postRepair : repair 9 0 7 sample r ∧
    ¬Immediate (Event.tapes 0 sample) (Event.path 0 r) 9 := by
  have site : Sibling (Event.path 0 r) 9 = 16 := by decide +kernel
  have here : ∀ b c : Bool, ∃ i : Fin 7, Pair ((Event.tapes 0 sample).pos i 11)
      (Alias29.step (Alias29.step 16 b) c) := by
    intro b c
    cases b <;> cases c
    · exact ⟨3,Or.inr (by decide +kernel)⟩
    · exact ⟨4,Or.inl (by decide +kernel)⟩
    · exact ⟨4,Or.inr (by decide +kernel)⟩
    exact ⟨5,Or.inl (by decide +kernel)⟩
  refine ⟨⟨Or.inl ?_,?_⟩,?_⟩
  · rw [site]
    change Joined (Event.tapes 0 sample) (35+1) 10 16
    intro b
    left
    change Joined (Event.tapes 0 sample) (34+1) 11 (Alias29.step 16 b)
    intro c
    obtain ⟨i,h⟩ := here b c
    exact joinedPair _ 34 h
  · rw [witnessIff]
    rintro ⟨i,p⟩
    have no : ¬DirectBy 0 9 r (sample i) := by
      by_cases e : i=6
      · subst i
        exact not_or.mpr ⟨by decide +kernel,fun h => loses.2.not_ge h.2⟩
      unfold DirectBy
      fin_cases i <;> first | contradiction | decide +kernel
    exact no p
  intro imm
  obtain ⟨i,p⟩ := imm false
  rw [site] at p
  have no : ¬Pair ((Event.tapes 0 sample).pos i 10) (Alias29.step 16 false) := by
    unfold Pair
    fin_cases i <;> decide +kernel
  exact no p

private theorem terminal : Event.terminal 0 (sample 6) = Event.terminal 0 r := by
  have eq : Event.last (sample 6) = Event.last r := by
    change PhysicalRanks.word (PhysicalRanks.rankEquiv.symm (splitRanks (rank low)).2).1 =
      PhysicalRanks.word (PhysicalRanks.rankEquiv.symm (splitRanks (rank target)).2).1
    unfold rank
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold Event.terminal
  rw [eq]
  rfl

theorem root : deepAt 5 0 7 sample r := by
  have offer (t : ℕ) (ht : t<44) (a : t ≠ 5) (b : t ≠ 9) :
      GoodSend (Event.tapes 0 sample) (Event.path 0 r) (Event.digits ∘ sample) (Event.digits r) t :=
    ⟨6,rfl,rest ⟨t,ht⟩ a b⟩
  refine ⟨⟨?_,?_⟩,by decide,firstRepair.1.2,firstRepair.2,?_⟩
  · intro t ht
    by_cases a : t=5
    · subst t; exact firstRepair.1.1
    by_cases b : t=9
    · subst t; exact postRepair.1.1
    exact Or.inr (offer t ht a b)
  · refine ⟨⟨6,Or.inr ?_⟩,⟨6,Or.inl ?_⟩,Or.inl ⟨6,Or.inr ?_⟩⟩ <;>
      simp [terminal]
  intro t ht
  exact Or.inl (Or.inr (offer t (by omega) (by omega) (by omega)))

def names : Names 7 := (2,⟨fun i => ⟨i.val,by omega⟩,by
  intro x y eq
  exact Fin.ext (congrArg (fun z : Fin 7 => z.val) eq)⟩)

theorem witness : pins 5 0 sample r names := by
  let f := firstFrame 0 r 5
  let p := Event.tapes 0 sample
  have l : f.marker p 6 1 0 0 := by
    unfold FrameOf.marker FrameOf.atSite Geometry.same Geometry.orient
    decide +kernel
  have m : f.marker p 6 1 1 1 := by
    unfold FrameOf.marker FrameOf.atSite Geometry.same Geometry.orient
    decide +kernel
  have h : f.marker p 6 1 2 2 := by
    unfold FrameOf.marker FrameOf.atSite Geometry.same Geometry.orient
    decide +kernel
  refine ⟨⟨root,?_⟩,l,m,h⟩
  intro z lo hi
  change z<2048 at hi
  by_cases a : z<512
  · exact ⟨1,by decide,0,0,l,by norm_num [FrameOf.covers,Geometry.size]; omega⟩
  by_cases b : z<1536
  · exact ⟨1,by decide,1,1,m,by norm_num [FrameOf.covers,Geometry.size]; omega⟩
  exact ⟨1,by decide,2,2,h,by norm_num [FrameOf.covers,Geometry.size]; omega⟩

#print axioms witness
#print axioms postRepair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
