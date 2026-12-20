import Uniform2754ChainWarmProofTraceShadowAgePage
import Uniform2754ChainWarmProofTraceShadowFeePage
import Uniform2754ChainWarmProofTraceShadowCertified

namespace WarmCore.Intake.Shadow.Loop
set_option exponentiation.threshold 2048

def checkRoot (P : Pages) (u : ℕ) (r : ℕ → ℕ → ℕ → ℕ) :=
  all (fun j => all (fun k =>
    let l := j+1
    let x := boundedWord (P 0 k (l-k) 0 0 0) 0
    Nat.ble (r l k 0) (x * (l.factorial * (u-1)^l * 2^52))) (j+2)) 28

theorem root_tests (P : Pages) (u : ℕ) (r : ℕ → ℕ → ℕ → ℕ) (ok : checkRoot P u r = true) :
    RootTests P u r := by
  intro k i hp hl
  rw [checkRoot, all_iff] at ok
  specialize ok (k+i-1) (by omega)
  rw [all_iff] at ok
  specialize ok k (by omega)
  have hs : stored 0 k i 0 0 0 0 0 0 := by unfold stored; omega
  simp only [Nat.ble_eq, show k+i-1+1 = k+i by omega, Nat.add_sub_cancel_left] at ok
  simp only [tableWord, if_pos hs, Layout.position, Layout.start, if_pos (show 0 ≤ 2 by decide),
    Nat.add_zero]
  exact ok

structure PageProof (S : Stream) (P Q : Pages) : Prop where
  zero : ∀ l k F, k ≤ l → l ≤ 28 → F ≠ 0 → S.digit l k F = 0
  root : checkRoot P S.u S.digit = true
  capA : ∀ s < 6, S.a s ≤ 2048
  capB : ∀ s < 6, S.b s ≤ 2048
  ratio : ∀ s, 1 ≤ (S.b s : ℚ)/S.a s
  ages : ∀ s < 6, 2 ≤ s → ∀ k i g F G, onPage k i g G → F ≤ min i 1 →
    checkAge s (P s k i g F G) (Q s k i g F G) (S.a s) (S.b s) k i g = true
  fees : ∀ s < 6, ∀ l i g F G, outputPage s l i g F G →
    checkFeePage s (S.a s) (S.b s) l i g F G P Q (S.bankCube s l) = true

theorem PageProof.cert {S : Stream} {P Q : Pages} (h : PageProof S P Q) : Certificate S P Q :=
  ⟨h.zero, root_tests _ _ _ h.root, h.capA, h.capB, h.ratio,
    fun s hs hs' => age_tests P Q hs' _ _ (h.ages s hs hs'),
    fun s hs => fee_tests P Q s _ _ _ (h.fees s hs)⟩

#print axioms PageProof.cert
end WarmCore.Intake.Shadow.Loop
