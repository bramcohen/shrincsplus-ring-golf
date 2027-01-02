import Uniform2754ChainWarmProofTraceLight
import Uniform2752WalkGuardSums
namespace WarmCore.Intake.Light
section
open Token
set_option exponentiation.threshold 65536

theorem acc_zero (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = 0) : accumulate f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem acc_congr {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j = g j) :
    accumulate f n = accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate, accumulate, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem acc_single (f : Nat → Nat) (n a : Nat) (h : ∀ j, j < n → j ≠ a → f j = 0) (ha : a < n) :
    accumulate f n = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accumulate]
    by_cases he : a = n
    · subst he
      rw [acc_zero f a (fun j hj => h j (by omega) (by omega))]
      omega
    · rw [ih (fun j hj hne => h j (by omega) hne) (by omega), h n (by omega) (by omega)]
      omega

theorem start_zero (r : Nat → Nat → Nat → Nat) (u q early late k i g c F G C : Nat)
    (h : g ≠ 0 ∨ c ≠ 0 ∨ G ≠ 0 ∨ C ≠ 0) :
    Flow.start r u q early late k i g c F G C = 0 := by
  unfold Flow.start
  have e : (g != 0 || c != 0 || G != 0 || C != 0 || k+i == 0) = true := by
    rcases h with h | h | h | h <;> simp [h]
  simp [e]

theorem eligible_root_zero (u q early late k i g c F G C : Nat)
    (h : g ≠ 0 ∨ c ≠ 0 ∨ G ≠ 0 ∨ C ≠ 0) :
    eligible (root u q early late) k i g c F G C = 0 := by
  unfold eligible root
  simp [start_zero digit u q early late k i g c F G C h]

theorem gross_root (u q early late k : Nat) :
    gross (eligible (root u q early late)) q k =
      accumulate (fun i => accumulate (fun F =>
        eligible (root u q early late) k i 0 0 F 0 0) 2) (q-k+1) := by
  unfold gross
  apply acc_congr
  intro i hi
  refine (acc_single _ _ 0 (fun g hg hne => ?_) (by omega)).trans ?_
  · apply acc_zero; intro c hc
    apply acc_zero; intro F hF
    apply acc_zero; intro G hG
    apply acc_zero; intro C hC
    exact eligible_root_zero u q early late k i g c F G C (Or.inl hne)
  refine (acc_single _ _ 0 (fun c hc hne => ?_) (by omega)).trans ?_
  · apply acc_zero; intro F hF
    apply acc_zero; intro G hG
    apply acc_zero; intro C hC
    exact eligible_root_zero u q early late k i 0 c F G C (Or.inr (Or.inl hne))
  apply acc_congr
  intro F hF
  refine (acc_single _ _ 0 (fun G hG hne => ?_) (by omega)).trans ?_
  · apply acc_zero; intro C hC
    exact eligible_root_zero u q early late k i 0 0 F G C (Or.inr (Or.inr (Or.inl hne)))
  refine (acc_single _ _ 0 (fun C hC hne => ?_) (by omega)).trans ?_
  · exact eligible_root_zero u q early late k i 0 0 F 0 C (Or.inr (Or.inr (Or.inr hne)))
  rfl
end
section
open Token
set_option exponentiation.threshold 65536

theorem acc_add (f g : Nat → Nat) (n : Nat) :
    accumulate (fun x => f x + g x) n = accumulate f n + accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate, accumulate, accumulate, ih]; omega

theorem acc_const (c n : Nat) : accumulate (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, Nat.add_mul, Nat.one_mul]

theorem add_div_le (a b d : Nat) (hd : 0 < d) : a / d + b / d ≤ (a + b) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

theorem acc_div_le (f : Nat → Nat) (d : Nat) (hd : 0 < d) (n : Nat) :
    accumulate (fun x => f x / d) n ≤ accumulate f n / d := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate, accumulate]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (add_div_le _ _ d hd)

theorem ceil_le (v d : Nat) (hd : 0 < d) : (v + (d-1)) / d ≤ v / d + 1 := by
  have h := Nat.add_div_right v hd
  exact Nat.le_trans (Nat.div_le_div_right (by omega)) (Nat.le_of_eq h)

def dd (u q : Nat) : Nat := u^q * 2^500

def wt (u q l : Nat) : Nat := comb q l * (u-1)^(q-l)

def vv (u q l k F : Nat) : Nat := wt u q l * digit l k F * 2^192

theorem dd_pos (u q : Nat) (hu : 1 ≤ u) : 0 < dd u q :=
  Nat.mul_pos (pow_pos (by omega) _) (Nat.two_pow_pos _)

theorem root_le (u q early late k i F : Nat) :
    root u q early late k i 0 0 F 0 0 ≤ (vv u q (k+i) k F + (dd u q - 1)) / dd u q := by
  unfold root Flow.start vv wt dd
  dsimp only
  split
  · exact Nat.zero_le _
  · try simp only []
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem entry_le (u q early late k i F : Nat) (hu : 1 ≤ u) :
    eligible (root u q early late) k i 0 0 F 0 0 ≤
      (if i < F ∨ root u q early late k i 0 0 F 0 0 = 0 then 0
        else vv u q (k+i) k F / dd u q + 1) := by
  by_cases h : i < F ∨ root u q early late k i 0 0 F 0 0 = 0
  · rw [if_pos h]
    rcases h with h | h
    · simp [eligible, h]
    · by_cases hi : i < F
      · simp [eligible, hi]
      · simp [eligible, hi, h]
  · rw [if_neg h]
    have hi : ¬ i < F := fun hi => h (Or.inl hi)
    have e : eligible (root u q early late) k i 0 0 F 0 0 = root u q early late k i 0 0 F 0 0 := by
      simp [eligible, hi]
    rw [e]
    exact Nat.le_trans (root_le u q early late k i F) (ceil_le _ _ (dd_pos u q hu))
end
end WarmCore.Intake.Light
