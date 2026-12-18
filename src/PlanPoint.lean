import PlanAge
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

def advanceAt (t : Fin 14) (u : Pulse) : ℚ :=
  if t.val<12 ∧ u=.send then 2 else 1
def tokenPrice (t : Fin 14) (u : Pulse) : ℚ :=
  if sharing u then 1/2 else if u=.none then 1 else advanceAt t u/1024

def rowPrice (t : Fin 14) (p : Plan) : ℚ :=
  ∏ d ∈ range (width 16 t), tokenPrice t (atD p d)
def tipPrice (seven : Bool) (e : Tip) : ℚ :=
  if hasBit e then 1/2 else if aliasAt e then aliases seven/1024 else 1
def planPrice (seven : Bool) (t : Fin 14) (p : Plan) : ℚ :=
  rowPrice t p * tipPrice seven p.2

theorem tokenNN (t : Fin 14) (u : Pulse) : 0 ≤ tokenPrice t u := by
  unfold tokenPrice advanceAt;split_ifs <;> norm_num
theorem tipNN (seven : Bool) (a : Tip) : 0 ≤ tipPrice seven a := by
  unfold tipPrice aliases;split_ifs <;> norm_num
theorem planNN (seven : Bool) (t : Fin 14) (p : Plan) : 0 ≤ planPrice seven t p :=
  mul_nonneg (prod_nonneg (fun _ _ => tokenNN _ _)) (tipNN _ _)

variable (x : Phys) (v : Path) (t : Fin 14) {q : ℕ} (B : Fin q → Path) (j : Fin q) (seven : Bool)

theorem advanceOK (n : ℕ) (hn : rangeAt t n) :
    boost v (liftPath x) n=advanceAt t (sigAt x v n) := by
  have m : n<38 ↔ t.val<12 := by
    constructor
    · intro e
      by_contra! k
      have u : offset 12 ≤ offset t := sum_le_sum_of_subset (range_mono k)
      exact (e.not_ge (show 38≤n from u.trans hn.1))
    · intro e
      have u : offset (t.val+1) ≤ offset 12 := sum_le_sum_of_subset (range_mono e)
      exact hn.2.1.trans_le u
  unfold boost advanceAt sigAt
  by_cases a : n<38 ∧ pulse (edge v n) (edge (liftPath x) n)=Pulse.send
  · rw [if_pos a,if_pos (show t.val<12 ∧ pulse (edge v n) (edge (liftPath x) n)=Pulse.send
        from ⟨m.mp a.1,a.2⟩)]
  · rw [if_neg a,if_neg (show ¬(t.val<12 ∧ pulse (edge v n) (edge (liftPath x) n)=Pulse.send)
        from fun e => a ⟨m.mpr e.1,e.2⟩)]

theorem edgeNN (n : ℕ) : 0 ≤ edgePrice x v n := by
  rw [edgePrice]
  split
  · apply mul_nonneg _ (zero_le_one.trans (boostNN _ _ _))
    rw [localCost]
    split
    · norm_num
    have a := (oldAge (stage n)).1
    cases memory x v n with
    | none => rw [gapPrice];positivity
    | some m => rw [gapPrice,ordinaryPrice];split_ifs <;> positivity
  · exact zero_le_one

theorem edgeLimit (n : ℕ) (win : rangeAt t n) :
    edgePrice x (B j) n ≤
      (if foreignHit (sigAt x (B j) n) then unitRate x B seven t j else 1)
      * tokenPrice t (sigAt x (B j) n) := by
  have g := win.2.2
  rw [edgePrice,seenAt,tokenPrice,foreignHit]
  by_cases c : sigAt x (B j) n=.none
  · have z := silent.mp c
    simp [c,sharing,z]
  rw [if_pos (And.intro g ((atTouch _ _ _).mp c)),localCost,advanceOK _ _ t n win]
  by_cases p : sharing (sigAt x (B j) n)
  · have y : sigAt x (B j) n≠Pulse.send := by rcases p with e|e <;> simp [e]
    rw [if_pos (show (edge (B j) n).1=(edge (liftPath x) n).1 from (atShare _ _ _).mp p)]
    simp [p,advanceAt,y]
  rw [if_neg (show (edge (B j) n).1≠(edge (liftPath x) n).1 from mt (atShare _ _ _).mpr p),
      if_pos (And.intro c p),if_neg p,if_neg c,rangeStage _ _ t.isLt win]
  have k := contactCost x B j seven n t t.isLt win
  apply le_trans (mul_le_mul_of_nonneg_right k (by unfold advanceAt;split <;> norm_num))
  exact le_of_eq (by ring)

theorem pointLimit (d : ℕ) (hd : d<width 16 t) :
    edgePrice x (B j) (offset t+d) ≤
      (if foreignHit (atD (plan x (B j) t) d) then unitRate x B seven t j else 1)
      * tokenPrice t (atD (plan x (B j) t) d) := by
  by_cases u : d < sizeAt t
  · rw [localPulse _ _ _ _ u]
    exact edgeLimit _ _ _ _ _ _ ((localRange t d).mpr u)
  have e : ¬offset t+d<43 := by
    intro m
    exact u ((localRange t d).mp ⟨by omega,by rw [nextOffset];omega,m⟩)
  rw [padPulse _ _ _ _ (le_of_not_gt u)]
  simp [edgePrice,seenAt,e,foreignHit,tokenPrice,sharing]

#print axioms pointLimit
end
end Short2755.Primary.Trio.Track.Block
