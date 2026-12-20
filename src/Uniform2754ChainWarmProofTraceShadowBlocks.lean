import Uniform2754ChainWarmProofTraceShadowPageProof

namespace WarmCore.Intake.Shadow.Loop

/-- Fixing the first two coordinates leaves at most forty age pages. -/
def ageBlock (P Q : Pages) (s a b k i : ℕ) :=
  all (fun g => all (fun F => all (fun G =>
    checkAge s (P s k i g F G) (Q s k i g F G) a b k i g)
    (min g 1+1)) (min i 1+1)) 10

def feeBlock (P Q : Pages) (D : Cube) (s a b l i : ℕ) :=
  all (fun g => all (fun F => all (fun G =>
    checkFeePage s a b l i g F G P Q (D l))
    (if s ≤ 1 then 1 else min g 1+1))
    (if s = 0 then 1 else min i 1+1))
    (if s = 0 then 1 else if s = 1 then 29-(l+i) else 10)

def ageLevel (P Q : Pages) (s a b k : ℕ) :=
  all (fun i => ageBlock P Q s a b k i) (10-k)

def feeLevel (P Q : Pages) (D : Cube) (s a b l : ℕ) :=
  all (fun i => feeBlock P Q D s a b l i) (if s = 0 then 29-l else 10)

theorem ages_of_levels {P Q : Pages} {s a b : ℕ}
    (h : ∀ k < 10, ageLevel P Q s a b k = true) :
    ∀ k i g F G, onPage k i g G → F ≤ min i 1 →
      checkAge s (P s k i g F G) (Q s k i g F G) a b k i g = true := by
  intro k i g F G hp hf
  unfold onPage at hp
  specialize h k (by omega)
  simp only [ageLevel, ageBlock, all_iff] at h
  exact h i (by omega) g (by omega) F (by omega) G (by omega)

theorem fees_of_levels {P Q : Pages} {D : Cube} {s a b : ℕ}
    (h : ∀ l < 10, feeLevel P Q D s a b l = true) :
    ∀ l i g F G, outputPage s l i g F G →
      checkFeePage s a b l i g F G P Q (D l) = true := by
  intro l i g F G hp
  unfold outputPage at hp
  specialize h l (by omega)
  simp only [feeLevel, feeBlock, all_iff] at h
  exact h i (by split <;> omega) g (by split_ifs <;> omega)
    F (by split <;> omega) G (by split <;> omega)

theorem checked_pages {S : Stream} {P Q : Pages}
    (zero : ∀ l k F, k ≤ l → l ≤ 28 → F ≠ 0 → S.digit l k F = 0)
    (root : checkRoot P S.u S.digit = true)
    (ha : ∀ s < 6, S.a s ≤ 2048) (hb : ∀ s < 6, S.b s ≤ 2048)
    (hr : ∀ s, 1 ≤ (S.b s : ℚ)/S.a s)
    (ages : ∀ s < 6, 2 ≤ s → ∀ k < 10, ageLevel P Q s (S.a s) (S.b s) k = true)
    (fees : ∀ s < 6, ∀ l < 10, feeLevel P Q (S.bankCube s) s (S.a s) (S.b s) l = true) :
    PageProof S P Q :=
  ⟨zero,root,ha,hb,hr,fun s hs he => ages_of_levels (ages s hs he),
    fun s hs => fees_of_levels (fees s hs)⟩

#print axioms checked_pages
end WarmCore.Intake.Shadow.Loop
