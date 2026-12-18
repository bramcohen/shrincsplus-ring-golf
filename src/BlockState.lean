import BlockCounts
import AgeBound
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
structure State where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  h : ℕ
  deriving DecidableEq

def State.total (a : State) := a.k+a.x+a.y+a.z+a.h
def State.advance (a : State) (q r i : ℕ) : State :=
  ⟨i,a.k+r-i,a.x,a.y,min a.z (q-a.k-r-a.x-a.y)⟩

def State.accepts (a : State) (q t r i : ℕ) :=
  a.total ≤ q ∧ i ≤ a.k+r ∧ a.k+r+a.x+(if t<13 then a.y else 0) ≤ q

def State.coeff (a : State) (q t r : ℕ) (seven : Bool) :=
  poly (trigger t seven (q-a.total) (a.h+a.z) (if t=13 then a.y else 0)) r

variable {q : ℕ} (x : Phys) (v : Fin q → Path) {seven : Bool}
def H : ℕ → ℕ
  | 0 => 0
  | s+1 => min (Z x v s).card
      (q-(K x v s).card-(R x v s).card-(X x v s).card-(Y x v s).card)

def state (s : ℕ) : State :=
  ⟨(K x v s).card,(X x v s).card,(Y x v s).card,(Z x v s).card,H x v s⟩

theorem follows (s : ℕ) (h : s<13) :
    state x v (s+1) = (state x v s).advance q (R x v s).card (K x v (s+1)).card := by
  simp only [state,State.advance,departures x v s (by omega),Y,Z,H]

theorem fitStep (a : State) (q r i : ℕ) (c : i ≤ a.k+r)
    (n : a.k+r+a.x+a.y ≤ q) : (a.advance q r i).total ≤ q := by
  unfold State.advance State.total
  simp only
  omega

theorem fit (s : ℕ) (hs : s<14) (target : ordinaryTarget x seven) :
    (state x v s).total ≤ q := by
  cases s with
  | zero =>
    simp only [State.total,state,X,Y,Z,H,card_empty,Nat.add_zero]
    exact (card_le_univ _).trans_eq (Fintype.card_fin q)
  | succ s =>
    rw [follows x v s (by omega)]
    apply fitStep
    · change _ ≤ (K x v s).card + _
      rw [←triggers x v s (by omega)]
      exact card_le_card (endInvolved x v s (by omega))
    · exact capacity x v s (by omega) target

theorem valid (s : ℕ) (hs : s<14) (target : ordinaryTarget x seven) :
    (state x v s).accepts q s (R x v s).card (K x v (s+1)).card := by
  refine ⟨fit x v _ hs target,?_,?_⟩
  · change _ ≤ (K x v s).card + _
    rw [←triggers x v s hs]
    exact card_le_card (endInvolved x v s hs)
  · split
    · exact capacity x v s (by assumption) target
    · rw [Nat.add_zero,show s=13 by omega]
      exact finalCapacity _ _ target

theorem promoted (s : ℕ) (hs : s<14) (target : ordinaryTarget x seven) :
    (V x v s).card ≤ H x v s := by
  cases s with
  | zero => simp [V,H]
  | succ s =>
    have k : s<13 := by omega
    have a : Disjoint (U x v s) (Y x v s) :=
      disjoint_left.mpr (fun i p b => (by have := (twoAge x v target s (by omega) i p b).1;omega))
    have b : Disjoint (Z x v s) (X x v s) ∧ Disjoint (Z x v s) (Y x v s) := by
      cases s with
      | zero => simp [Z]
      | succ s =>
        rw [Z,X,Y]
        refine ⟨?_,(separate x v s (by omega) target).symm⟩
        apply disjoint_left.mpr
        intro i h u
        have := (twoAge x v target s (by omega) i (mem_sdiff.mp u).1 h).1
        omega
    let B := U x v s ∪ X x v s ∪ Y x v s
    have d : Disjoint (Z x v s \ U x v s) B := by
      apply disjoint_left.mpr
      intro i hi bi
      obtain ⟨z,u⟩ := mem_sdiff.mp hi
      rcases mem_union.mp bi with h|h
      · exact (mem_union.mp h).elim u (disjoint_left.mp b.1 z)
      · exact disjoint_left.mp b.2 z h
    have lim : (Z x v s \ U x v s).card+B.card ≤ q := by
      rw [←card_union_of_disjoint d]
      exact (card_le_univ _).trans_eq (Fintype.card_fin q)
    unfold B at lim
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨a,separate _ _ _ (by omega) target⟩),
      card_union_of_disjoint (oneAge _ _ target _ (by omega)),triggers _ _ _ (by omega)] at lim
    rw [V,H]
    exact le_min (card_le_card sdiff_subset) (by omega)

theorem coeffBound (s : ℕ) (hs : s<14) (target : ordinaryTarget x seven) (r : ℕ) :
    let a := state x v s
    poly (trigger s seven (q-(a.k+a.x+a.y+a.z+(V x v s).card))
      ((V x v s).card+a.z) (if s=13 then a.y else 0)) r ≤ a.coeff q s r seven := by
  have b := fit x v _ hs target
  have c := promoted x v _ hs target
  simp only [State.total,state] at b
  simp only [State.coeff,State.total,state]
  exact conservative _ _ _ _ _ _ _ _ _ c (by omega)

#print axioms valid
#print axioms follows
#print axioms coeffBound
end
end Short2755.Primary.Trio.Track.Block
