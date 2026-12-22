import Uniform2754IncompleteSideDigits
namespace Uniform2754.SideEval.Wide

def atDigit (w i : Nat) (xs : Items) := xs.map fun e => (e.1,digit w i e.2)
def Limited (w B : Nat) (xs : Items) := ∀ e ∈ xs, Below w B e.2

variable {w B scale U : Nat} {xs : Items}

theorem tallyDigits (a : Nat) (h : Limited w B xs) (room : xs.length*B < 2^w) (i : Nat) :
    digit w i (tally a xs) = tally a (atDigit w i xs) ∧
    digit w i (tally a xs) ≤ xs.length*B := by
  induction xs generalizing i with
  | nil => simp [atDigit,tally]
  | cons e xs ih =>
    obtain ⟨x,z⟩ := e
    rw [List.length_cons,Nat.succ_mul] at room ⊢
    have small (j : Nat) : digit w j z < B := h (x,z) (by simp) j
    have tail : Limited w B xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have r : xs.length*B < 2^w := by omega
    have next := ih tail r
    simp only [tally,atDigit,List.map_cons]
    split
    · have e (j : Nat) : digit w j z + digit w j (tally a xs) < 2^w := by
        have := (next j).2
        have := small j
        omega
      rw [digitAdd i e]
      exact ⟨congrArg (Nat.add _) (next i).1, by have := (next i).2; have := small i; omega⟩
    simp only [Nat.zero_add]
    exact ⟨(next i).1,by have := (next i).2; omega⟩

theorem tallyMono (a : Nat) (ys : Items) : tally a ys ≤ tally 0 ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons e ys ih =>
    obtain ⟨x,z⟩ := e
    rw [tally,tally,if_pos (Nat.zero_le _)]
    exact Nat.add_le_add (by split <;> omega) ih

theorem readDigits (a i : Nat) (h : Limited w B xs) (seed : Below w B scale)
    (room : (xs.length+1)*B ≤ 2^w) :
    digit w i (scale+tally a xs) = digit w i scale + tally a (atDigit w i xs) := by
  rw [Nat.succ_mul] at room
  have pos := seed 0
  have eq := tallyDigits a h (by omega)
  have e (j : Nat) : digit w j scale + digit w j (tally a xs) < 2^w := by
    have := (eq j).2
    have := seed j
    omega
  rw [digitAdd i e,(eq i).1]

theorem passed (a : Nat) (h : Limited w B xs) (seed : Below w B scale)
    (room : (xs.length+1)*B ≤ 2^w) (ok : Below w U (scale+tally 0 xs)) :
    Below w U (scale+tally a xs) := by
  intro i
  have e := ok i
  rw [readDigits 0 i h seed room] at e
  rw [readDigits a i h seed room]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (tallyMono _ _) _) e

#print axioms passed
end Uniform2754.SideEval.Wide
