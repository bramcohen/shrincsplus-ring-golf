import Uniform2754RimArithmeticScaleSlots
import Uniform2754RimArithmeticScaleWins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

theorem run_clears (hs : List ℕ) (u : Cut) (i : ℕ) (t v : Word) (w : ℤ) :
    runSlots hs u (fun p _ _ => if clears i p t v then w else 0) =
    if wins hs.length i t v then (2:ℤ)^hs.length * w else 0 := by
  induction hs generalizing u i with
  | nil => simp [runSlots,clears,wins]
  | cons H hs ih =>
    rw [runSlots]
    let g := fun s : Bool =>
      if !s || decide (v[i]?.getD 0 < t[i]?.getD 0) then
        if wins hs.length (i+1) t v then (2:ℤ)^hs.length * w else 0
      else 0
    have e (s : Sym) (z : Cut) :
        runSlots hs z (fun p _ _ => if clears i (s::p) t v then w else 0) = g s.1 := by
      unfold g
      cases h : (!s.1 || decide (v[i]?.getD 0 < t[i]?.getD 0)) <;>
        simp only [clears,h,Bool.false_and,Bool.true_and,Bool.false_eq_true,
          ↓reduceIte,run_zero,ih]
    simp only [e]
    rw [slot_total H u g]
    unfold g
    by_cases h : t[i]?.getD 0 ≤ v[i]?.getD 0
    · simp [wins,h,not_lt_of_ge h,pow_succ',mul_assoc]
    · simp [wins,h,lt_of_not_ge h]

theorem cast_sum_map {α : Type} (L : List α) (f : α → ℕ) :
    ((L.map f).sum : ℤ) = (L.map fun a => (f a : ℤ)).sum := by
  induction L <;> simp_all

theorem run_lose (hs : List ℕ) (u : Cut) (i : ℕ) (t : Word) :
    runSlots hs u (fun p _ _ => (lose i p t : ℤ)) = paidWord hs.length i t := by
  simp only [lose,cast_sum_map,Nat.cast_ite,Nat.cast_zero]
  rw [run_sum hs u words (fun v p _ _ => if clears i p t v.1 then v.2 else 0)]
  simp only [run_clears,paidWord]

theorem run_y (hs : List ℕ) (u : Cut) (i : ℕ) (t : Word) :
    runSlots hs u (fun p _ _ => (y i p t : ℤ)) = 0 := by
  induction hs generalizing u i with
  | nil => rfl
  | cons H hs ih =>
    rw [runSlots]
    let g := fun z : Bool => if z then (2:ℤ)^i * paidWord hs.length (i+1) t else 0
    have e (s : Sym) (v : Cut) :
        runSlots hs v (fun p _ _ => (y i (s::p) t : ℤ)) = g s.2.2 := by
      unfold g
      cases h : s.2.2
      · simp [y,h,ih]
      · simp only [y,h,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        rw [run_add hs v (fun p _ _ => (2:ℤ)^i * lose (i+1) p t)
          (fun p _ _ => (y (i+1) p t : ℤ)),ih,add_zero]
        rw [run_mul hs v ((2:ℤ)^i) (fun p _ _ => lose (i+1) p t),run_lose]
    simp only [e]
    exact slot_open H u g

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
