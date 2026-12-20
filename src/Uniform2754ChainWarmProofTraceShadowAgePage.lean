import Uniform2754ChainWarmProofTraceShadowSchema
import Uniform2754ChainWarmProofTraceShadowFlat

namespace WarmCore.Intake.Shadow.Loop
set_option exponentiation.threshold 2048

def checkAge (s p q a b k i g : ℕ) :=
  all (fun U =>
    let M := min (9-k) U
    let z := diag s p a b U (2^1024) (M+1)
    all (fun m =>
      let w := Layout.decode (Layout.word q (Checkpoint.start (9-k) U + m))
      Nat.ble (z / (2^1024)^m % (2^1024)) (a^U * Nat.factorial 9 * w))
      (M+1))
    (29-(k+i+g))

theorem age_tests (P Q : Pages) {s : ℕ} (hs : 2 ≤ s) (a b : ℕ)
    (pages : ∀ k i g F G, onPage k i g G → F ≤ min i 1 →
      checkAge s (P s k i g F G) (Q s k i g F G) a b k i g = true) :
    AgeTests P Q s a b := by
  intro k i g F G U m hp hf hU hm
  have h := pages k i g F G hp hf
  rw [checkAge, all_iff] at h
  specialize h U (by omega)
  dsimp only at h
  rw [all_iff] at h
  specialize h m (by omega)
  rw [Nat.ble_eq, diag_eq P hs hp hf hU] at h
  rw [checkpointWord, Checkpoint.address_start, Nat.sub_add_cancel (show m ≤ U by omega)]
  exact h

#print axioms age_tests
end WarmCore.Intake.Shadow.Loop
