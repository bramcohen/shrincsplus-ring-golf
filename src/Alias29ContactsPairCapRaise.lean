import Alias29ContactsPairCapMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

def broadList : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,t => (if t=0 then 4 else 8)::broadList n (t-1)
theorem broadListOK (n t : ℕ) : validRates (broadList n t) := by
  induction n generalizing t with
  | zero => simp [validRates,broadList]
  | succ n ih =>
    intro j h
    rw [broadList,List.mem_cons] at h
    rcases h with e|e
    · rw [e];split <;> decide
    exact ih _ j e

theorem broadListHigh {f : ℕ → ℚ} (hf : rises f) (n t : ℕ) (L M : List ℕ)
    (l : L.length+M.length ≤ n) (x : L.length≤t)
    (lo : ∀ i ∈ L,i≤8) (hi : ∀ i ∈ M,i≤4) (r : ℕ) :
    laterCost f (L++M) r ≤ laterCost f (broadList n t) r := by
  induction n generalizing t L M r with
  | zero =>
    have e : L=[] := List.length_eq_zero_iff.mp (by omega)
    have g : M=[] := List.length_eq_zero_iff.mp (by omega)
    rw [e,g];exact le_rfl
  | succ n ih =>
    rw [broadList]
    cases L with
    | cons j L =>
      simp only [List.length_cons] at x l
      have a := lo j (by simp)
      rw [List.cons_append]
      exact laterRaise hf (broadListOK _ _) (by split <;> omega) (by omega)
        (ih _ L M (by omega) (by omega) (fun i v => lo i (by simp [v])) hi) r
    | nil =>
      rw [List.nil_append]
      cases M with
      | nil =>
        exact (ih (t-1) [] [] (by simp) (by simp) (by simp) (by simp) r).trans
          (upperExtra hf (broadListOK _ _) _ r)
      | cons j M =>
        have a := hi j (by simp)
        simp only [List.length_cons,List.length_nil] at l
        exact laterRaise hf (broadListOK _ _) (by split <;> omega) (by omega)
          (ih _ [] M (by simp;omega) (by simp) (by simp) (fun i v => hi i (by simp [v]))) r
#print axioms broadListHigh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
