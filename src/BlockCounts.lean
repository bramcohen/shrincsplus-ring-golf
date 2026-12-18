import BlockLabels
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {q : ℕ} (x : Phys) (v : Fin q → Path)

def K (s : ℕ) := univ.filter fun i => active x (v i) s
def U (s : ℕ) := univ.filter fun i => used x (v i) s
def R (s : ℕ) := U x v s \ K x v s
def X : ℕ → Finset (Fin q)
  | 0 => ∅
  | s+1 => U x v s \ K x v (s+1)
def Y : ℕ → Finset (Fin q)
  | 0 => ∅
  | s+1 => X x v s
def Z : ℕ → Finset (Fin q)
  | 0 => ∅
  | s+1 => Y x v s
def V : ℕ → Finset (Fin q)
  | 0 => ∅
  | s+1 => Z x v s \ U x v s

theorem startInvolved (s : ℕ) (h : s<14) : K x v s ⊆ U x v s := by
  intro i a
  exact mem_filter.mpr ⟨mem_univ i,startUsed x _ s h (mem_filter.mp a).2⟩
theorem endInvolved (s : ℕ) (h : s<14) : K x v (s+1) ⊆ U x v s := by
  intro i a
  exact mem_filter.mpr ⟨mem_univ i,endUsed x _ s h (mem_filter.mp a).2⟩
theorem triggers (s : ℕ) (h : s<14) :
    (U x v s).card=(K x v s).card+(R x v s).card := by
  have a := startInvolved x v s h
  have b := card_le_card a
  rw [R,card_sdiff_of_subset a];omega

theorem departures (s : ℕ) (h : s<14) :
    (X x v (s+1)).card=(K x v s).card+(R x v s).card-(K x v (s+1)).card := by
  rw [X,card_sdiff_of_subset (endInvolved x v s h),triggers x v s h]

variable {seven : Bool}
theorem oneAge (target : ordinaryTarget x seven) (s : ℕ) (hs : s<14) :
    Disjoint (U x v s) (X x v s) := by
  cases s with
  | zero => simp [X]
  | succ s =>
    apply disjoint_left.mpr
    intro i a b
    rw [X,mem_sdiff] at b
    have z := cooldown x (v i) seven target s (s+1) (by omega) hs
      (mem_filter.mp b.1).2 ⟨(mem_filter.mp a).2,fun e => b.2 (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
    omega

theorem twoAge (target : ordinaryTarget x seven) (s : ℕ) (hs : s<14)
    (i : Fin q) (a : i ∈ U x v s) (b : i ∈ Y x v s) :
    s=13 ∧ i ∉ K x v s := by
  cases s with
  | zero => simp [Y] at b
  | succ s =>
    rw [Y] at b
    have d : i ∉ K x v (s+1) := fun e => disjoint_left.mp
      (oneAge x v target s (by omega)) (endInvolved _ _ s (by omega) e) b
    cases s with
    | zero => simp [X] at b
    | succ s =>
      rw [X,mem_sdiff] at b
      have z := cooldown x (v i) seven target s (s+1+1) (by omega) hs
        (mem_filter.mp b.1).2 ⟨(mem_filter.mp a).2,fun e => d (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
      exact ⟨by omega,d⟩

theorem separate (s : ℕ) (hs : s<14) (target : ordinaryTarget x seven) :
    Disjoint (X x v s) (Y x v s) := by
  cases s with
  | zero => simp [X]
  | succ s =>
    rw [X,Y]
    exact (oneAge x v target s (by omega)).mono_left sdiff_subset

theorem capacity (s : ℕ) (hs : s<13) (target : ordinaryTarget x seven) :
    (K x v s).card+(R x v s).card+(X x v s).card+(Y x v s).card ≤ q := by
  have k : s<14 := by omega
  have dy : Disjoint (U x v s) (Y x v s) :=
    disjoint_left.mpr (fun i a b => (by have := (twoAge x v target s k i a b).1;omega))
  rw [←triggers x v s k,←card_union_of_disjoint (oneAge x v target s k),
    ←card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,separate x v s k target⟩)]
  exact (card_le_univ _).trans_eq (Fintype.card_fin q)

theorem finalCapacity (target : ordinaryTarget x seven) :
    (K x v 13).card+(R x v 13).card+(X x v 13).card ≤ q := by
  rw [←triggers x v 13 (by decide),←card_union_of_disjoint (oneAge x v target 13 (by decide))]
  exact (card_le_univ _).trans_eq (Fintype.card_fin q)

#print axioms capacity
#print axioms finalCapacity
#print axioms departures
end
end Short2755.Primary.Trio.Track.Block
