import Uniform2754ChainWarmProofTraceShadowFeeLoop
import Uniform2754ChainWarmProofTraceShadowSchema

namespace WarmCore.Intake.Shadow.Loop
set_option exponentiation.threshold 2048

def charge (s a b l i g F G : ℕ) (P Q : Pages) (D : Sheet) (d : ℕ) :=
  if s ≤ 1 then
    collect l (initialWeight Cell.mk l i g F G a b (tableWord P s)) D
  else collect l (feeWeight l i g F G (checkpointWord Q s) d) D

def checkFeePage (s a b l i g F G : ℕ) (P Q : Pages) (D : Sheet) :=
  let den := if s ≤ 1 then a^9 * Nat.factorial 9 * 2^500 else 2^500
  all (fun d =>
    let w := charge s a b l i g F G P Q D d
    Nat.blt (w / (2^1280)^(2*l+1)) (2^1280) &&
      all (fun j =>
        let p := P (s+1) (j/2) (l-j/2) i (j%2) F
        let y := boundedWord p (Layout.position (s+1) (g+d) g G)
        Nat.ble (w / (2^1280)^j % (2^1280)) (Nat.mul y den)) (2*l+1))
    (if s ≤ 1 then 1 else 29-(l+i+g))

def outputPage (s l i g F G : ℕ) : Prop :=
  l ≤ 9 ∧ l+i+g ≤ 28 ∧ F ≤ min i 1 ∧ G ≤ min g 1 ∧
  (s = 0 → g = 0 ∧ F = 0) ∧ (s ≥ 1 → i ≤ 9) ∧
  (s ≤ 1 → G = 0) ∧ (s ≥ 2 → g ≤ 9)

theorem fee_tests (P Q : Pages) (s a b : ℕ) (D : Cube)
    (pages : ∀ l i g F G, outputPage s l i g F G →
      checkFeePage s a b l i g F G P Q (D l) = true) : FeeTests P Q s a b D := by
  rintro ⟨k,i,g,c,F,G,C⟩ d ht
  dsimp only at ht ⊢
  have hs := ht
  unfold stored at hs
  have h := pages (k+i) g c G C (by unfold outputPage; omega)
  rw [checkFeePage, all_iff] at h
  specialize h d (by split <;> omega)
  dsimp only at h
  rw [Bool.and_eq_true, Nat.blt_eq, all_iff] at h
  obtain ⟨hguard,hslot⟩ := h
  specialize hslot (2*k+F) (by omega)
  rw [Nat.ble_eq, show (2*k+F)/2 = k by omega, show (2*k+F)%2 = F by omega,
    Nat.add_sub_cancel_left] at hslot
  simp only [charge, collect_eq] at hguard hslot
  unfold initialWord feeWord
  rw [tableWord, if_pos ht]
  exact ⟨hguard,hslot⟩

#print axioms fee_tests
end WarmCore.Intake.Shadow.Loop
