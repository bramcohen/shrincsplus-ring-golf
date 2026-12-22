import Uniform2754LightWitnessWindow

/-! UNTESTED. Traverse the arrival word once. Skip empty blocks.
A failed check on any live digit contributes more than the entire
budget, so an accepted total also certifies every live row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000

def checkedTerm (q : ℕ) (w : Window) (budget : ℕ) (T : ℕ → ℕ) (ok : ℕ → Bool)
    (x digit : ℕ) : ℕ :=
  if digit = 0 then 0 else
  if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then
    if ok x then digit * T x else budget+1
  else 0

def checkedSplit (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (budget : ℕ)
    (T : ℕ → ℕ) (ok : ℕ → Bool) :=
  splitDigits (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
    (checkedTerm q w budget T ok) depth ((q+1)^2)
    (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) 0

theorem checkedSplit_sound {depth : ℕ} {i : Fin 3} {q : ℕ} {w : Window} {budget : ℕ}
    {T : ℕ → ℕ} {ok : ℕ → Bool}
    (paid : 2^144 * checkedSplit depth i q w budget T ok ≤ budget) :
    (∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      ok x = true) ∧ 2^144 * tableLoop i q w T ≤ budget := by
  let cost := fun x => checkedTerm q w budget T ok x (digitArrival i q w x)
  have total : 2^144 * (∑ x ∈ range ((q+1)^2), cost x) ≤ budget := by
    unfold checkedSplit at paid
    rw [splitDigits_eq _ (checkedTerm q w budget T ok) (by intro x; simp [checkedTerm]), consumeDigits_eq] at paid
    simpa only [cost, digitArrival, Nat.zero_add] using paid
  have live (x : ℕ) (hx : x < (q+1)^2)
      (act : w.k+w.x+x%(q+1)+x/(q+1) ≤ q) (nz : digitArrival i q w x ≠ 0) :
      ok x = true := by
    have small : cost x ≤ budget := by
      have one : cost x ≤ ∑ j ∈ range ((q+1)^2), cost j :=
        single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
      exact one.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^144)).trans total)
    by_contra bad
    simp only [cost, checkedTerm, if_neg nz, if_pos act, if_neg bad] at small
    omega
  refine ⟨live, ?_⟩
  rw [tableLoop_eq]
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) total
  intro x hx
  by_cases nz : digitArrival i q w x = 0
  · simp [nz, cost, checkedTerm]
  by_cases act : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · simp only [cost, checkedTerm, if_neg nz, if_pos act,
      if_pos (live x (mem_range.mp hx) act nz), le_refl]
  · simp only [cost, checkedTerm, if_neg nz, if_neg act, le_refl]

#print axioms checkedSplit_sound

def witnessRowOK (q : ℕ) (w : Window) (wit : ℕ → RowWitness) (B : ℕ → CellBounds)
    (x : ℕ) : Bool :=
  let r := wit x
  decide (r.M = q-w.k-w.x-x%(q+1)-x/(q+1)) &&
    coldCheck r.M r.b r.A r.C r.X r.Y && checkCells r (B x)

def checkSplitWindow (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (limit : ℕ)
    (wit : ℕ → RowWitness) (B : ℕ → CellBounds) : Bool :=
  let budget := limit * vDen gridUnit q w (q-w.k-w.x) 0
  decide (2^144 * checkedSplit depth i q w budget (witnessTable q w wit)
    (witnessRowOK q w wit B) ≤ budget)

theorem checkWitnessWindow_of_split {depth : ℕ} {i : Fin 3} {q : ℕ} {w : Window}
    {limit : ℕ} {wit : ℕ → RowWitness} {B : ℕ → CellBounds}
    (hw : w.k+w.x ≤ q) (ok : checkSplitWindow depth i q w limit wit B = true) :
    checkWitnessWindow i q w limit wit B = true := by
  simp only [checkSplitWindow, decide_eq_true_eq] at ok
  obtain ⟨live, paid⟩ := checkedSplit_sound ok
  simp only [checkWitnessWindow, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  refine ⟨?_, paid⟩
  intro e he l hl
  have small : e < q+1 := by omega
  have ex : (e+(q+1)*l)%(q+1) = e := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  have lx : (e+(q+1)*l)/(q+1) = l := by
    rw [Nat.add_mul_div_left _ _ (show 0 < q+1 by omega), Nat.div_eq_of_lt small, Nat.zero_add]
  have bound : e+(q+1)*l < (q+1)^2 := by
    calc
      e+(q+1)*l < (q+1)+(q+1)*l := Nat.add_lt_add_right small _
      _ = (q+1)*(l+1) := by ring
      _ ≤ (q+1)^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  by_cases nz : digitArrival i q w (e+(q+1)*l) = 0
  · rw [if_pos nz]
  rw [if_neg nz]
  have h := live _ bound (by rw [ex, lx]; omega) nz
  simpa only [witnessRowOK, ex, lx] using h

#print axioms checkWitnessWindow_of_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
