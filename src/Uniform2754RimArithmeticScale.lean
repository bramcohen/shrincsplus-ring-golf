import Uniform2754RimArithmeticScaleSlots
import Uniform2754RimArithmeticDefRank
import Uniform2754RimArithmeticScaleContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
section
def wins : ℕ → ℕ → Word → Word → Bool
  | 0,_,_,_ => true
  | n+1,i,t,v =>
    decide (t[i]?.getD 0 ≤ v[i]?.getD 0) && wins n (i+1) t v

def paidWord (n i : ℕ) (t : Word) : ℤ :=
  (words.map fun v => if wins n i t v.1 then (2:ℤ)^n * v.2 else 0).sum

theorem wins_total :
    (words.map fun z => (z.2 : ℤ) * paidWord 4 0 z.1).sum = 16 * 13095 := by
  decide +kernel

#print axioms wins_total
end

section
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

end

theorem run_kernel (hs : List ℕ) (u : Cut) (c f i : ℕ) :
    runSlots hs u (fun p _ _ => (kernel p c f i : ℤ)) =
      (32400:ℤ)^(78-c-f) *
        (words.map fun z => (z.2:ℤ) *
          runSlots hs u (fun p _ _ => (coeff p z.1 c f i : ℤ))).sum := by
  simp only [kernel,cast_sum_map,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [run_mul hs u ((32400:ℤ)^(78-c-f))
    (fun p _ _ => (words.map fun z => (z.2:ℤ) * coeff p z.1 c f i).sum)]
  rw [run_sum hs u words (fun z p _ _ => (z.2:ℤ) * coeff p z.1 c f i)]
  have e (z : Word × ℕ) := run_mul hs u (z.2:ℤ) (fun p _ _ => (coeff p z.1 c f i : ℤ))
  simp only [e]

theorem tiny_block {T : Moments} {m : ℤ} (h : Tiny T m)
    (hs : List ℕ) (A : ℕ) (len : hs.length = 4) :
    Tiny (block hs A T) (16 * 13095 * 32400^77 * m) := by
  intro u
  refine ⟨?_,?_,?_⟩
  · simp only [block,contract_zero h,run_zero]
  · simp only [block,contract_alias h,mul_comm _ m]
    rw [run_mul hs u m (fun p _ _ => (kernel p 0 1 1 : ℤ)),run_kernel]
    simp [coeff_alias,run_y]
  · simp only [block,contract_center h,mul_comm _ m]
    rw [run_mul hs u m (fun p _ _ => (kernel p 1 0 1 : ℤ)),run_kernel]
    simp only [coeff_center,run_lose,len,wins_total]
    change m * ((32400:ℤ)^77 * (16 * 13095)) = _
    ring

theorem tiny_earlier :
    Tiny earlier (16 * 13095 * 32400^77 * (16 * 13095 * 32400^77 * (2320 * 1020^77))) :=
  tiny_block (tiny_block tiny_guards [5,4,3,2] 56 rfl) [9,8,7,6] (256-77) rfl

theorem transfer_small :
    transfer 0 0 = 0 ∧ transfer 0 1 = 0 ∧ transfer 1 0 = 272861 / 3071728980000000 := by
  obtain ⟨z,h,c⟩ := tiny_earlier (0,0)
  unfold transfer numerator
  rw [z,h,c]
  decide +kernel

#print axioms tiny_block
#print axioms transfer_small
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
