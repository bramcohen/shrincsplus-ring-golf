import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §2.1 of the note Uniform2754WorkerThreeWalkGuard (the seed): the live mass of the root.
At the seed only `g = c = G = C = 0` can contribute (`eligible_root_zero`), so
`gross (eligible (root u q early late)) q k` is the double sum over `(i,F)` of the eligible root entries
at `g = c = G = C = 0` (`gross_root`). Core Lean only. -/
namespace WarmCore.Intake.Light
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

#print axioms acc_single
#print axioms eligible_root_zero
#print axioms gross_root
end WarmCore.Intake.Light
