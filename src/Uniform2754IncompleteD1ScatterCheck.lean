import Uniform2754IncompleteD1ScatterColumn

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitAdd guard)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily (jumpUnit)
namespace Scatter

def routeCode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (2^b)^d + routeCode b ds

theorem routeDigit {b : ℕ} (hb : 0 < b) (ds : List ℕ) (small : ds.length < 2^b) (i : ℕ) :
    digit b i (routeCode b ds) = ds.count i := by
  induction ds generalizing i with
  | nil => simp [routeCode]
  | cons d ds ih =>
    rw [List.length_cons] at small
    have h (j) := ih (by omega) j
    rw [routeCode,digitAdd]
    · rw [jumpUnit b hb,h,List.count_cons]
      by_cases eq : i = d
      · simp [eq,add_comm]
      simp [eq,Ne.symm eq]
    intro j
    rw [jumpUnit b hb,h]
    have bound := List.count_le_length (a:=j) (l:=ds)
    split <;> omega

def check (b k : ℕ) (p : ℕ → Scatter) (routes : ℕ → List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check b k p routes n && decide ((routes n).length < 2^b) &&
    Nat.beq (column b k p n) (routeCode b (routes n))

theorem checkedMatrix {b k n : ℕ} {p : ℕ → Scatter} {routes : ℕ → List ℕ}
    (hb : 0 < b) (room : weightSum k p < 2^b) (ok : check b k p routes n = true)
    {j : ℕ} (hj : j < n) (d : ℕ) : matrix k p j d = (routes j).count d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [←columnDigit hb p room,ok.2,routeDigit hb _ ok.1.2]
    exact ih ok.1.1 lt

theorem checkedRead {b k n w x t : ℕ} {p : ℕ → Scatter} {routes : ℕ → List ℕ}
    (hb : 0 < b) (room : weightSum k p < 2^b) (ok : check b k p routes n = true)
    (hw : 0 < w) (ht : t ≤ w) (src : guard w n t x = true)
    (cap : weightSum k p * 2^t < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, (routes j).count d * digit w j x := by
  rw [guardedRead p hw ht src cap]
  apply sum_congr rfl
  intro j hj
  rw [checkedMatrix hb room ok (mem_range.mp hj)]

#print axioms checkedRead
end Scatter
end Uniform2754.D1.Fresh
