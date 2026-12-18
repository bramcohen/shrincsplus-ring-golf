import Alias29Eligible
import Alias29LowDigits
import Alias29SharedPhase
namespace Alias29.Integer
open Radix
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
theorem belowWidth (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < B) :
    digits f n < B^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have d := ih fun i hi => h i (by omega)
    have w := Nat.mul_le_mul_left (B^n) (h n (by omega))
    change B^n * (f n + 1) ≤ B^n * B at w
    rw [Nat.mul_succ] at w
    rw [digits,shifted,pow_succ,mul_comm (f n)]
    omega
def narrow (x : ℕ) := x < B^66 ∧ ∀ i < 66, unpack B x i < 2^240
theorem narrowTerminal (q k l z h : ℕ) (hh : h≤z) : narrow (terminal 16 q k l z h) := by
  have h1 : 0 < denom := by decide +kernel
  have h2 : 0 < zm := by decide +kernel
  have bound (i : ℕ) :
      point k (amount k l z h false) (amount k l z h true * top 16 q * 2^16)
        (denom*2048^(l+z)) (bot 16 k) i ≤ S :=
    pointCap _ _ _ _ _ _ (by positivity) (by unfold bot;positivity) (amountCap _ _ _ _ _ hh)
  constructor
  · exact belowWidth _ _ (fun i _ => (bound i).trans_lt (by decide : S < B))
  intro i hi
  rw [readTerminal _ _ _ _ _ _ _ (by decide) hh hi]
  exact (bound i).trans_lt (by decide)
theorem baseSafe (u q : ℕ) : singleSafe q (uniform u q 0) := by
  intro k _
  rw [uniform]
  have h := amountCap k 0 (q-k) 0 false (Nat.zero_le _)
  rw [zero_add] at h
  have : 0 < denom := by decide +kernel
  exact (ceilCap _ _ _ (by positivity) (Nat.mul_le_mul_right S h)).trans_lt (by decide)
end Alias29.Integer
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
def VerifiedSize (u q : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ 10 → Integer.shapeSafe q j (Integer.phase u q (11-j)) ∧
    Integer.singleSafe q (Integer.uniform u q (11-j))
theorem nextWord {u q j : ℕ} {s : Count} (h : VerifiedSize u q) (hj : 1≤j) (hl : j ≤ 11)
    (hc : soundCount q s) (he : eligible j s) (hq : q≤28) :
    Integer.narrow (Integer.phase u q (11-j) s.loc) := by
  by_cases hn : j = 11
  · subst j
    change Integer.narrow (Integer.stopAt q s.loc)
    unfold Integer.stopAt
    rw [inspectLoc (countFits hc hq)]
    simp only [canonEq]
    exact Integer.narrowTerminal _ _ _ _ _ hc.2.2.2.1
  have e := wordOfShape hc he (by omega) (h j hj (by omega)).1
  exact ⟨Integer.wordSmall e,Integer.digitSmall e⟩
#print axioms nextWord
end Short2755.Primary.RootGame.Alias29.Reentry
