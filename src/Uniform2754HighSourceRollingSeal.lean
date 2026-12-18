import Uniform2754HighSourceRollingPulse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 2800000

def agrees : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => decide (x≤y) && agrees xs ys

theorem paid {x y : List ℕ} (a : agrees x y=true) (i : ℕ) : get x i ≤ get y i := by
  induction x generalizing i y with
  | nil => simp [get]
  | cons x xs ih =>
    cases y with
    | nil => simp [agrees] at a
    | cons y ys =>
      simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at a
      cases i with
      | zero => exact a.1
      | succ n => exact ih a.2 n

abbrev Ledger := List (List ℕ)
def lookup : Ledger → ℕ → List ℕ
  | [],_ => []
  | x::_,0 => x
  | _::xs,n+1 => lookup xs n

def certified (n : ℕ) (x y : Ledger) :=
  (List.range (n+1)).all fun k => agrees (lookup x k) (curve (n+1-k) (lookup y k))

def limit (x : Ledger) (k i : ℕ) := (get (lookup x k) i:ℚ)/2^128
def prices (y : Ledger) := seed (fun k => perRole (lookup y k))

theorem charged {n : ℕ} {x y : Ledger} (s : certified n x y=true) (k i : ℕ) (hi : k+i≤n) :
    limit x k i ≤ charge radius (fun h => h.factorial * prices y (terminal k h)) i := by
  have p := List.all_eq_true.mp s k (List.mem_range.mpr (by omega))
  unfold limit prices
  simp only [atSeed]
  have h : i<n+1-k := by omega
  rw [show (fun j => j.factorial * perRole (lookup y k) j)=lift (lookup y k) by
    funext j
    have q : (j.factorial:ℚ)≠0 := by positivity
    unfold perRole
    field_simp,←curveEq _ h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast paid p i) (by positivity)
#print axioms charged
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
