import Uniform2754CarrierCheckedRow
import Uniform2754CarrierWindow

/-! Evaluate at most 29 destinations, independent of the initial occupancy. -/
namespace Uniform2754.CarrierRawMenu
open CarrierDerivative Finset

def offset (a : ℕ) (f : Slot) : Slot := fun i => f (a+i)

theorem offset_paths (fs : List Slot) (a i : ℕ) :
    paths (fs.map (offset a)) i = paths fs (a+i) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,paths,offset,ih,Nat.add_assoc]

def runAt (fs : List Slot) (a B : ℕ) :=
  (fs.map (offset a)).foldl (window 29 B) (point 0)

theorem run_eq (fs : List Slot) (a B : ℕ) :
    runAt fs a B = (fs.map (offset a)).foldl (step 29 B) (point 0) := by
  have h : window 29 B = step 29 B := funext fun u => funext (window_eq 29 B u)
  rw [runAt,h]

def fits (fs : List Slot) (a B : ℕ) :=
  every (fun i => decide (runAt fs a 1 i < B)) 29

noncomputable def certify (seed : List ℕ) (fs : List Slot) (a e B : ℕ)
    (len : fs.length ≤ 4) (small : fits fs a B = true) : Checked :=
  checkedMenu seed fs a e (fun v => reprice B (runAt fs a B) 0 (v+e) e) (by
    intro v x
    have mass (i : ℕ) (hi : i < 29) :
        (fs.map (offset a)).foldl (step 29 1) (point 0) i < B := by
      rw [← run_eq]
      exact of_decide_eq_true (every_true _ small _ hi)
    have ok : agrees 29 (runAt fs a B) ((fs.map (offset a)).foldl (step 29 B) (point 0)) :=
      fun i _ => by rw [run_eq]
    rw [reprice_eq (fs:=fs.map (offset a)) (by simpa using len) (by decide) ok mass,
      offset_paths,Nat.add_zero])

#print axioms certify
end Uniform2754.CarrierRawMenu
