import Uniform2754ChainLateProofDpPad

/-! The bits of each recorded lane are exactly its eligibility dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] (A : ℕ → Finset I) (b : ℕ)

def wordAt : ℕ → I → ℕ
  | 0, _ => 0
  | t+1, i => if t/4 = b ∧ i ∈ A t then wordAt t i ||| dateMask t else wordAt t i

theorem word_bit (t : ℕ) (i : I) (d : ℕ) :
    (wordAt A b t i).testBit d = true ↔ d < 4 ∧ 4*b+d < t ∧ i ∈ A (4*b+d) := by
  induction t with
  | zero => simp [wordAt]
  | succ t ih =>
    rw [wordAt]
    split
    next h =>
      rw [Nat.testBit_or,Bool.or_eq_true,ih,dateMask,Nat.testBit_two_pow,decide_eq_true_eq]
      by_cases e : 4*b+d = t
      · rw [e]
        exact iff_of_true (.inr (by omega)) ⟨by omega,by omega,h.2⟩
      · have no : t%4 ≠ d := by omega
        rw [or_iff_left no]
        have eq : 4*b+d < t+1 ↔ 4*b+d < t := by omega
        rw [eq]
    next h =>
      rw [ih]
      constructor
      · exact fun ⟨a,l,m⟩ => ⟨a,by omega,m⟩
      · rintro ⟨a,l,m⟩
        have ne : 4*b+d ≠ t := by
          intro e
          rw [e] at m
          exact h ⟨by omega,m⟩
        exact ⟨a,by omega,m⟩

def tracked : ℕ → Finset I
  | 0 => ∅
  | t+1 => if t/4 = b then tracked t ∪ A t else tracked t

theorem tracked_iff (t : ℕ) (i : I) :
    i ∈ tracked A b t ↔ ∃ u, u < t ∧ u/4 = b ∧ i ∈ A u := by
  induction t with
  | zero => simp [tracked]
  | succ t ih =>
    have eq : tracked A b (t+1) = tracked A b t ∪ (if t/4 = b then A t else ∅) := by
      rw [tracked]
      split <;> simp
    rw [eq,mem_union,ih]
    constructor
    · rintro (⟨u,lt,e,m⟩|m)
      · exact ⟨u,by omega,e,m⟩
      · split at m
        next e => exact ⟨t,by omega,e,m⟩
        next => simp at m
    · rintro ⟨u,lt,e,m⟩
      by_cases same : u = t
      · subst u
        exact .inr (by simpa [e] using m)
      · exact .inl ⟨u,by omega,e,m⟩

theorem word_zero {t : ℕ} {i : I} (off : i ∉ tracked A b t) : wordAt A b t i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  have no : ¬(wordAt A b t i).testBit d = true := by
    rw [word_bit]
    rintro ⟨a,l,m⟩
    exact off ((tracked_iff _ _ _ _).mpr ⟨_,l,by omega,m⟩)
  simpa using no

theorem empty_block (t : ℕ) (start : t ≤ 4*b) : tracked A b t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i h
  obtain ⟨u,lt,e,_⟩ := (tracked_iff _ _ _ _).mp h
  omega

#print axioms word_bit
#print axioms word_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
