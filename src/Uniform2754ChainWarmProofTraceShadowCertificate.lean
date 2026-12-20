import Uniform2754ChainWarmProofTraceShadowRootPage

namespace WarmCore.Intake.Shadow
set_option exponentiation.threshold 2048

/-- Integer obligations for one width. The two page families are shared
between stages, so every input to a check is the preceding output. -/
structure Certificate (S : Stream) (P Q : Pages) : Prop where
  zero : ∀ l k F, k ≤ l → l ≤ 28 → F ≠ 0 → S.digit l k F = 0
  root : RootTests P S.u S.digit
  capA : ∀ s < 6, S.a s ≤ 2048
  capB : ∀ s < 6, S.b s ≤ 2048
  ratio : ∀ s, 1 ≤ (S.b s : ℚ)/S.a s
  ages : ∀ s < 6, 2 ≤ s → AgeTests P Q s (S.a s) (S.b s)
  fees : ∀ s < 6, FeeTests P Q s (S.a s) (S.b s) (S.bankCube s)

namespace Certificate
variable {S : Stream} {P Q : Pages} (h : Certificate S P Q)

def rows (s : ℕ) := rowAt (h.ratio s) (S.bankCube s)

theorem upper : UpperRun h.rows 28 6 S.seed (tableQ P (2^256)) where
  initial := checked_root P S h.zero h.root
  step := fun s hs => checked_step P Q _ (by norm_num) s _ _ (S.ha s) (h.capA s hs)
    (h.capB s hs) (h.ratio s) (S.bankCube s) (h.ages s hs) (h.fees s hs)

#print axioms upper
end Certificate
end WarmCore.Intake.Shadow
