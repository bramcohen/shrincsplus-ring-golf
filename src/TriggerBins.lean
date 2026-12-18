import LocalLane
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable {q : ℕ} (x : Phys) (v : Fin q → Path) {seven : Bool}
def oldBin (s : ℕ) := Z x v s ∪ V x v s
def baseBin (s : ℕ) := (K x v s ∪ X x v s ∪ Y x v s ∪ oldBin x v s)ᶜ
def youngBin (s : ℕ) := if s=13 then Y x v s else ∅
def eligible (s : ℕ) := baseBin x v s ∪ oldBin x v s ∪ youngBin x v s

theorem xy (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) :
    Disjoint (K x v s ∪ X x v s) (Y x v s) := by
  exact disjoint_union_left.mpr
    ⟨disjoint_left.mpr (fun j a b => (twoAge x v h s hs j (startInvolved x v s hs a) b).2 a),
      separate x v s hs h⟩

theorem zxy (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) :
    Disjoint (K x v s ∪ X x v s ∪ Y x v s) (Z x v s) := by
  cases s with
  | zero => simp [Z]
  | succ s =>
    have m : s<14 := by omega
    have d : Disjoint (U x v s) (Y x v s) :=
      disjoint_left.mpr (fun j a b => (by have := (twoAge x v h s m j a b).1;omega))
    rw [Z,Y,X]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨d.mono_left (endInvolved x v s m),d.mono_left sdiff_subset⟩,separate x v s m h⟩

theorem vxyz (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) :
    Disjoint (K x v s ∪ X x v s ∪ Y x v s ∪ Z x v s) (V x v s) := by
  cases s with
  | zero => simp [V]
  | succ s =>
    have m : s<14 := by omega
    have z := zxy x v s m h
    have d : Disjoint (U x v s) (Z x v s \ U x v s) :=
      disjoint_left.mpr (fun _ u a => (mem_sdiff.mp a).2 u)
    rw [V,Z,Y,X]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨d.mono_left (endInvolved x v s m),d.mono_left sdiff_subset⟩,
      ((disjoint_union_left.mp (disjoint_union_left.mp z).1).2).mono_right sdiff_subset⟩,
      (disjoint_union_left.mp z).2.mono_right sdiff_subset⟩

theorem bins (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) :
    (baseBin x v s).card=q-((state x v s).k+(state x v s).x+(state x v s).y+
      (state x v s).z+(V x v s).card) ∧
    (oldBin x v s).card=(V x v s).card+(state x v s).z ∧
    (youngBin x v s).card=(if s=13 then (state x v s).y else 0) ∧
    Disjoint (baseBin x v s) (oldBin x v s) ∧
    Disjoint (baseBin x v s ∪ oldBin x v s) (youngBin x v s) := by
  have p := disjoint_union_left.mp (vxyz x v s hs h)
  have m := disjoint_union_right.mpr ⟨zxy x v s hs h,p.1⟩
  have n := disjoint_union_left.mp m
  have b : Disjoint (baseBin x v s) (oldBin x v s) :=
    disjoint_left.mpr (fun _ a z => (mem_compl.mp a) (mem_union_right _ z))
  refine ⟨?_,?_,?_,b,?_⟩
  · rw [baseBin,oldBin,card_compl,Fintype.card_fin,card_union_of_disjoint m,
      card_union_of_disjoint (xy x v s hs h),
      card_union_of_disjoint ((oneAge x v h s hs).mono_left (startInvolved x v s hs)),
      card_union_of_disjoint p.2,←Nat.add_assoc _ (Z x v s).card]
    rfl
  · rw [oldBin,card_union_of_disjoint p.2,add_comm];rfl
  · unfold youngBin;split <;> rfl
  · unfold youngBin;split
    · exact disjoint_union_left.mpr ⟨disjoint_left.mpr (fun _ a y =>
        (mem_compl.mp a) (mem_union_left _ (mem_union_right _ y))),n.2.symm⟩
    · simp

theorem eligibleTrigger (s : ℕ) (hs : s<14) (h : ordinaryTarget x seven) :
    R x v s ⊆ eligible x v s := by
  intro j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  by_cases y : j ∈ Y x v s
  · exact mem_union_right _ (by rw [youngBin,if_pos (twoAge x v h s hs j a y).1];exact y)
  apply mem_union_left
  by_cases z : j ∈ oldBin x v s
  · exact mem_union_right _ z
  apply mem_union_left
  unfold baseBin
  rw [mem_compl,mem_union,mem_union,mem_union]
  exact fun e => e.elim (fun c => c.elim (fun d => d.elim b
    (disjoint_left.mp (oneAge x v h s hs) a)) y) z

#print axioms bins
#print axioms eligibleTrigger
end
end Short2755.Primary.Trio.Track.Block
