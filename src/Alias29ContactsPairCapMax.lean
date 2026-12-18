import Alias29ContactsPairCapRaise
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def broadRates (n : ℕ) := if n≤1 then List.replicate n 16 else 16::broadList n 2
theorem broadRatesOK (n : ℕ) : validRates (broadRates n) := by
  intro j h
  unfold broadRates at h
  split at h
  · rw [List.mem_replicate] at h;omega
  rw [List.mem_cons] at h
  rcases h with rfl|h
  · exact le_rfl
  exact broadListOK n 2 j h

theorem lengthRates (w : Window) (q : ℕ) (v : validState w q) :
    (endRates w q).length ≤ q-w.k := by
  have a := v.2.1.2.2
  have b := v.2.2.2
  simp only [endRates,List.length_append,List.length_replicate]
  split_ifs <;> omega

theorem raiseAll {f : ℕ → ℚ} (hf : rises f) (L : List ℕ) (m : ℕ) (l : L.length ≤ m)
    (ok : validRates L) (r : ℕ) :
    laterCost f L r ≤ laterCost f (List.replicate m 16) r := by
  induction m generalizing L r with
  | zero =>
    have t : L=[] := List.length_eq_zero_iff.mp (by omega)
    rw [t];exact le_rfl
  | succ m ih =>
    have u : validRates (List.replicate m 16) := by
      intro j h;rw [List.mem_replicate] at h;omega
    rw [List.replicate_succ]
    cases L with
    | nil => exact (ih [] (by simp) ok r).trans (upperExtra hf u _ _)
    | cons j L =>
      have v := ok j (by simp)
      rw [List.length_cons] at l
      exact laterRaise hf u v v (ih L (by omega) (fun a h => ok a (List.mem_cons_of_mem j h))) _

theorem raiseTail {f : ℕ → ℚ} (hf : rises f)
    (w : Window) (q : ℕ) (v : validState w q) (r : ℕ) :
    laterCost f (endRates w q) r ≤ laterCost f (broadRates (q-w.k)) r := by
  unfold broadRates
  split
  · exact raiseAll hf _ _ (lengthRates w q v) (endRatesOK _ _) r
  let L := List.replicate (min w.tz w.z) 8
  let X := List.replicate (w.z-min w.tz w.z) 4
  let Z := List.replicate (q-w.k-w.x-w.y-w.z) (if w.z=4 then 4 else 1)
  have a := v.2.2.2
  have t := v.2.2.1.2.1
  have p : (X++L++Z).Perm (L++(X++Z)) := by
    rw [←List.append_assoc]
    exact (List.perm_append_comm).append_right Z
  have u (s) : laterCost f (X++L++Z) s ≤ laterCost f (broadList (q-w.k) 2) s := by
    rw [laterPerm f p]
    apply broadListHigh hf
    · simp only [X,L,Z,List.length_replicate,List.length_append];omega
    · simp only [L,List.length_replicate];omega
    · intro i h;simp only [L,List.mem_replicate] at h;omega
    intro i h
    simp only [X,Z,List.mem_append,List.mem_replicate] at h
    split_ifs at h <;> omega
  change laterCost f (List.replicate (if w.ty=2 then 1 else 0) 16 ++ X ++ L ++ Z) r ≤ _
  by_cases y : w.ty=2
  · simp only [if_pos y,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
    exact laterRaise hf (broadListOK _ _) le_rfl le_rfl u r
  simp only [if_neg y,List.replicate_zero,List.nil_append]
  exact (u r).trans (upperExtra hf (broadListOK _ _) _ _)
#print axioms raiseTail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
