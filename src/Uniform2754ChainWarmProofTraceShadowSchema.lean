import Uniform2754ChainWarmProofTraceShadowTable
import Uniform2754ChainWarmProofTraceShadowUpper

namespace WarmCore.Intake.Shadow
set_option exponentiation.threshold 2048

def sampleSlot (z : Cell) := armIndex (z.k+z.i) z.k z.F

def active (z : Cell) : Prop :=
  z.k+z.i ≤ 9 ∧ z.F ≤ 1 ∧ z.G ≤ min z.g 1 ∧ z.C ≤ min z.c 1

instance (z : Cell) : Decidable (active z) := by unfold active; infer_instance

def rowAt {a b : ℕ} (hr : 1 ≤ (b : ℚ)/a) (D : Cube) (z : Cell) : Row Cell Cell.size z :=
  if active z then
    transition Cell.mk (fun _ _ _ _ _ _ _ => rfl) 28 (z.k+z.i) z.g z.c z.G z.C rfl hr
      (slotRate (z.k+z.i) (sampleSlot z) (D (z.k+z.i))) (slotRate_nonneg _ _ _)
  else Row.empty _ _

def AgeTests (P Q : Pages) (s a b : ℕ) : Prop :=
  ∀ k i g F G U m, onPage k i g G → F ≤ min i 1 →
    k+i+g+U ≤ 28 → m ≤ min (9-k) U →
    AgePoly.packet (fun c C => Cell.mk k i g c F G C) (tableWord P s) (decide (s = 2))
      a b U (min (9-k) U) (2^1024) / (2^1024)^m % (2^1024) ≤
      (a^U * Nat.factorial 9) * checkpointWord Q s k i g F G U m

def FeeTests (P Q : Pages) (s a b : ℕ) (D : Cube) : Prop :=
  ∀ (z : Cell) (d : ℕ), stored (s+1) z.k z.i z.g z.c z.F z.G z.C d →
    let l := z.k+z.i
    let w := if s ≤ 1 then initialWord Cell.mk l z.g z.c z.G z.C a b (2^1280)
      (tableWord P s) (D l)
      else feeWord (2^1280) l z.g z.c z.G z.C (checkpointWord Q s) d (D l)
    let den := if s ≤ 1 then a^9 * Nat.factorial 9 * 2^500 else 2^500
    w / (2^1280)^(2*l+1) < 2^1280 ∧
      w / (2^1280)^(2*z.k+z.F) % (2^1280) ≤ tableWord P (s+1) z d * den

def tableQ (P : Pages) (S : ℚ) (s : ℕ) (z : Cell) (d : ℕ) :=
  (tableWord P s z d : ℚ)/S

theorem checked_step (P Q : Pages) (S : ℚ) (hS : 0 < S)
    (s a b : ℕ) (ha : 0 < a) (ha' : a ≤ 2048) (hb : b ≤ 2048)
    (hr : 1 ≤ (b : ℚ)/a) (D : Cube)
    (age : 2 ≤ s → AgeTests P Q s a b) (fee : FeeTests P Q s a b D) (z : Cell) :
    Below 28 z.size ((rowAt hr D z).nextK 28 (tableQ P S s)) (tableQ P S (s+1) z) := by
  intro d hd
  have hn : 0 ≤ tableQ P S (s+1) z d := div_nonneg (Nat.cast_nonneg _) hS.le
  by_cases h : active z
  · rw [rowAt, if_pos h]
    obtain ⟨hl,hf,hg,hC⟩ := h
    by_cases ht : stored (s+1) z.k z.i z.g z.c z.F z.G z.C d
    · have hk : z.k+z.F ≤ z.k+z.i := by unfold stored at ht; omega
      have test := fee z d ht
      dsimp only at test
      by_cases hs : s ≤ 1
      · have hd0 : d = 0 := by unfold stored at ht; omega
        subst d
        rw [if_pos hs, if_pos hs] at test
        exact initial_step Cell.mk (size := Cell.size) (x := z) (fun _ _ _ _ _ _ _ => rfl)
          _ _ _ _ _ rfl hl hf hk ha hr (tableWord P s) _ S (early_support P hs)
          (Nat.two_pow_pos 1280) hS _ test.1 test.2
      · rw [if_neg hs, if_neg hs] at test
        have hs' : 2 ≤ s := by omega
        exact late_step Cell.mk (size := Cell.size) (x := z) (fun _ _ _ _ _ _ _ => rfl)
          _ _ _ _ _ rfl hl hg hf hk d hd (decide (s = 2)) ha ha' hb hr S hS
          (tableWord P s) (checkpointWord Q s) _ _ (off_page P hs')
          (fun k i g F G _ _ => late_support P hs' k i g F G) (table_bound P s)
          (age hs') test.1 test.2
    · refine le_trans (le_of_eq ?_) hn
      exact omitted Cell.mk (size := Cell.size) (x := z) (fun _ _ _ _ _ _ _ => rfl)
        s z.k z.i z.g z.c z.F z.G z.C rfl hl hf hg hC hr (tableQ P S s) _
        (by
          intro k i g c F G C u hu
          rw [tableQ, off_table P s k i g c F G C u hu, Nat.cast_zero, zero_div]) d hd ht
  · rw [rowAt, if_neg h, Row.next_empty]
    exact hn

#print axioms checked_step
end WarmCore.Intake.Shadow
