import Uniform2754IncompleteSideReady

namespace Uniform2754.SideEval.Wide.Lane

variable {p : Lane} {r b : Nat}

theorem passAt (pass : (p.row 0).2.2 = true) (hr : r ≤ p.last) :
    (p.row r).2.2 = true := by
  induction r with
  | zero => exact pass
  | succ r ih =>
    have e : p.row r = p.tick r (p.row (r+1)) := nextRow _ _ _ _ _ _ _ hr
    have h := ih (by omega)
    rw [e] at h
    exact (Bool.and_eq_true _ _ |>.mp h).1

theorem storedPrice (ok : p.Valid) (pass : (p.row 0).2.2 = true)
    (lo : r < b) (hi : b ≤ p.stop) (reach : start b ≤ r+p.gap) :
    (b,prices (p.cost b) (p.row b).1 p.seed) ∈ (p.row r).2.1 := by
  have small := ok.stop
  induction eq : b-r generalizing r with
  | zero => omega
  | succ k ih =>
    have e : p.row r = p.tick r (p.row (r+1)) := nextRow _ _ _ _ _ _ _ (by omega)
    rw [e]
    apply (memInsert _ _ _ _).mpr
    by_cases h : b = r+1
    · subst b
      exact Or.inl rfl
    have h' : r+1 ≤ p.last := by omega
    have sorted := (rowReady ok h' (passAt pass h')).active.sorted
    exact Or.inr ((inTrim _ _ _ sorted).mpr
      ⟨ih (r := r+1) (by omega) (by omega) (by omega), reach⟩)

def vector (p : Lane) (r a : Nat) := p.seed + tally a (p.row r).1

def output (p : Lane) (r b : Nat) :=
  digit p.w (p.index b) (p.cost b (p.vector b (r+p.gap+1)))

theorem vectorCover (ok : p.Valid) (pass : (p.row 0).2.2 = true)
    (hr : r < p.stop) (a : Nat) (ha : p.floorAt r ≤ a) (xs : List Nat) (nd : xs.Nodup)
    (legal : ∀ b ∈ xs, r < b ∧ b ≤ p.stop ∧ a ≤ start b ∧ start b ≤ r+p.gap) :
    total (p.output r) xs ≤ digit p.w (p.index r) (p.vector r a) := by
  have small := ok.stop
  have h : r < p.last := by omega
  have tab := (rowReady ok (Nat.le_of_lt h) (passAt pass (Nat.le_of_lt h))).active
  have eq : (p.row r).1 = p.items r (p.row r).2.1 := by
    rw [show p.row r = p.tick r (p.row (r+1)) from nextRow _ _ _ _ _ _ _ h]
    rfl
  rw [vector,eq,readTotal ok tab.sorted (Nat.le_trans tab.len (Nat.sub_le _ _)) tab.limited a _ ha]
  refine Nat.le_trans (dominated id _ Prod.fst _ _ _ (by simpa using nd) ?_)
    (Nat.le_add_left _ _)
  intro b hb _
  obtain ⟨lo,hi,left,reach⟩ := legal b hb
  refine ⟨_,storedPrice ok pass lo hi reach,rfl,?_⟩
  have h' := Nat.le_trans hi small
  have sorted := (rowReady ok h' (passAt pass h')).sorted
  simp only [contribution,if_pos left]
  rw [shiftedQuery (Nat.le_of_lt lo) hi,lookupPrices _ sorted]
  exact Nat.le_refl _

theorem vectorSeed (ok : p.Valid) (pass : (p.row 0).2.2 = true)
    (a : Nat) (ha : p.floorAt p.stop ≤ a) :
    p.scale ≤ digit p.w (p.index p.stop) (p.vector p.stop a) := by
  have h := ok.stop
  have seed : p.scale ≤ digit p.w (p.index p.stop) p.seed := by
    simpa [index] using ok.unit
  by_cases e : p.stop = p.last
  · rw [vector,e]
    simpa [row,atRow,sweep,emptyFrame,tally,index,e] using ok.unit
  have tab := (rowReady ok h (passAt pass h)).active
  have eq : (p.row p.stop).1 = p.items p.stop (p.row p.stop).2.1 := by
    rw [show p.row p.stop = p.tick p.stop (p.row (p.stop+1)) from nextRow _ _ _ _ _ _ _ (by omega)]
    rfl
  rw [vector,eq,readTotal ok tab.sorted (Nat.le_trans tab.len (Nat.sub_le _ _)) tab.limited a _ ha]
  exact Nat.le_trans seed (Nat.le_add_right _ _)

#print axioms vectorSeed
#print axioms vectorCover
end Uniform2754.SideEval.Wide.Lane
