import Uniform2754ChainOrderedProofNativeInteger
import Alias29Radix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes
open Finset _root_.Alias29.Radix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

abbrev Levels := ℕ → ℕ → ℕ → ℕ

def lane (T : Levels) (M : Finset ℕ) (L : List Tick) (a r d : ℕ) :=
  ∑ j ∈ M, if d ≤ j then tickRun (T j) L (j-d) a r else 0

def act (R : ℕ) (t : Tick) (F : ℕ → ℕ → ℕ) (a r : ℕ) :=
  t.idle * F a r + t.fresh * F a (r+1) + t.joins * F (a+1) r +
    t.select * (F a r / R)

def run (R m : ℕ) (T : Levels) (M : Finset ℕ) (L : List Tick) :=
  L.foldr (act R) (fun a r => _root_.Alias29.Radix.encode R (m+1) (fun d => if d ∈ M then T d a r else 0))

variable {R m A B : ℕ} {T : Levels} {M : Finset ℕ} {L : List Tick}

theorem nil (T : Levels) (M : Finset ℕ) (a r d : ℕ) :
    lane T M [] a r d = if d ∈ M then T d a r else 0 := by
  unfold lane
  have off (j : ℕ) (h : j ≠ d) :
      (if d ≤ j then tickRun (T j) [] (j-d) a r else 0) = 0 := by
    by_cases hd : d ≤ j
    · simp [hd,tickRun,show j-d ≠ 0 by omega]
    simp [hd]
  by_cases h : d ∈ M
  · rw [sum_eq_single_of_mem d h (fun j _ ne => off j ne), if_pos h]
    simp [tickRun]
  rw [if_neg h]
  exact sum_eq_zero fun j hj => off j (fun eq => h (eq ▸ hj))

theorem cons (T : Levels) (M : Finset ℕ) (L : List Tick) (t : Tick) (a r d : ℕ) :
    lane T M (t::L) a r d =
      t.idle * lane T M L a r d + t.fresh * lane T M L a (r+1) d +
      t.joins * lane T M L (a+1) r d + t.select * lane T M L a r (d+1) := by
  simp only [lane, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hd : d ≤ j
  · rw [if_pos hd, if_pos hd, if_pos hd, if_pos hd]
    change tickStep t (tickRun (T j) L) (j-d) a r = _
    by_cases h : d = j
    · subst d
      simp [tickStep]
    simp [tickStep,show j-d ≠ 0 by omega,show d+1 ≤ j by omega,Nat.sub_sub]
  simp [hd, show ¬ d+1 ≤ j by omega]

theorem bound (base : ∀ j ∈ M, ∀ a r, T j a r ≤ A)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B) (a r d : ℕ) :
    lane T M L a r d ≤ A * B^L.length := by
  induction L generalizing a r d with
  | nil =>
    rw [nil, List.length_nil, pow_zero, mul_one]
    split
    · next h => exact base d h a r
    exact Nat.zero_le _
  | cons t L ih =>
    have p := size t (by simp)
    have q := ih (fun t ht => size t (List.mem_cons_of_mem _ ht))
    rw [cons, List.length_cons, pow_succ, ← mul_assoc, mul_comm (A * B^L.length)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ p)
    simp only [add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (q _ _ _)) (Nat.mul_le_mul_left _ (q _ _ _)))
      (Nat.mul_le_mul_left _ (q _ _ _))) (Nat.mul_le_mul_left _ (q _ _ _))

theorem shift (g : ℕ → ℕ) (small : g 0 < R) (stop : g (m+1) = 0) :
    _root_.Alias29.Radix.encode R (m+1) g / R = _root_.Alias29.Radix.encode R (m+1) (fun d => g (d+1)) := by
  have hp : 0 < R := Nat.zero_le _ |>.trans_lt small
  have first : _root_.Alias29.Radix.encode R (m+1) g = g 0 + R * _root_.Alias29.Radix.encode R m (fun d => g (d+1)) := by
    unfold _root_.Alias29.Radix.encode
    rw [sum_range_succ',mul_sum,add_comm]
    simp only [pow_zero,mul_one,pow_succ]
    exact congrArg (g 0 + ·) (sum_congr rfl fun _ _ => by ring)
  rw [first, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt small, zero_add]
  simp only [_root_.Alias29.Radix.encode, sum_range_succ, stop, zero_mul, add_zero]

theorem run_eq (base : ∀ j ∈ M, ∀ a r, T j a r ≤ A)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B)
    (top : ∀ j ∈ M, j ≤ m) (hb : 1 ≤ B) (room : A * B^L.length < R) (a r : ℕ) :
    run R m T M L a r = _root_.Alias29.Radix.encode R (m+1) (lane T M L a r) := by
  induction L generalizing a r with
  | nil => simp [run,show lane T M [] a r = _ from funext (nil T M a r)]
  | cons t L ih =>
    have cost := fun u hu => size u (List.mem_cons_of_mem t hu)
    have free : A * B^L.length < R := lt_of_le_of_lt
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hb (Nat.le_succ L.length))) room
    have ok := ih cost free
    have hi : lane T M L a r (m+1) = 0 := by
      refine sum_eq_zero fun j hj => if_neg ?_
      have := top j hj
      omega
    change act R t (run R m T M L) a r = _
    rw [act,ok,ok,ok,shift _ ((bound base cost a r 0).trans_lt free) hi]
    simp only [_root_.Alias29.Radix.encode,cons,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem read (base : ∀ j ∈ M, ∀ a r, T j a r ≤ A)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B)
    (top : ∀ j ∈ M, j ≤ m) (hb : 1 ≤ B) (room : A * B^L.length < R) :
    run R m T M L 0 0 % R = ∑ j ∈ M, tickRun (T j) L j 0 0 := by
  rw [run_eq base size top hb room]
  have hp : 0 < R := Nat.zero_le _ |>.trans_lt room
  have h := _root_.Alias29.Radix.extract R hp (m+1) (lane T M L 0 0)
    (fun i _ => (bound base size 0 0 i).trans_lt room) 0 (Nat.succ_pos _)
  simpa only [_root_.Alias29.Radix.unpack,lane, Nat.zero_le, if_true, Nat.sub_zero] using h

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes
