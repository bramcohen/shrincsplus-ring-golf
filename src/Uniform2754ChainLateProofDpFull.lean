import Uniform2754ChainLateProofMaskSplits

/-! No thinning remains at the final date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

theorem full_splits (L : List ℕ) (f : List ℕ × List ℕ → ℚ)
    (off : ∀ q : List ℕ × List ℕ, q.1.length < L.length → f q = 0) :
    ((splits L).map f).sum = f (L,[]) := by
  induction L generalizing f with
  | nil => simp [splits]
  | cons a l ih =>
    rw [split_cons,ih]
    · rw [off (l,[a]) (by simp),add_zero]
    · intro q h
      rw [off _ (by simp; omega),off _ (by simp; omega),add_zero]

theorem full_thin (L : List ℕ) (k : ℕ) (hl : L.length ≤ k)
    (f : List ℕ × List ℕ → ℚ) :
    ((splits L).map fun q => thinWeight k L.length k q.1.length * f q).sum = f (L,[]) := by
  rw [full_splits]
  · simp [thinWeight,Nat.not_lt.mpr hl]
  · intro q h
    rw [thinWeight,if_pos (by omega),zero_mul]

variable (price : List ℕ → List ℕ → ℕ → Bool → ℚ)

def finalMasks (j : ℕ) (h : Hist) :=
  stepMasks (dateMask j) (if 0 < h.live && h.live ≤ 3 then 2 else 3)
    h.live h.liveMasks h.deadMasks

def finalFlags (j : ℕ) (h : Hist) :=
  let b := j/4*4
  stepFlags (b - (if j%4 < 2 then 12 else 8)) b j h.live h.flags h.pending false

def finalWeight (j : ℕ) (h : Hist) :=
  ∑ mode ∈ range (if h.pending then 3 else 1),
    (1 : ℚ) / 2 ^ h.live * (if h.pending then pairWeight (rebated j (j/4*4) j h.flags) mode else 1)

theorem final_eq (j pi ph pz : ℕ) (h : Hist) (hl : h.liveMasks.length ≤ h.live)
    (admitAll : ∀ mode ∈ range (if h.pending then 3 else 1),
      admitsProfile j (j/4*4) (h.live + (if mode = 2 then 1 else 0)) h.count
        (finalFlags j h) pi ph pz = true) :
    finalOp j price pi ph pz h =
      finalWeight j h * price (finalMasks j h).1 (finalMasks j h).2 j true := by
  unfold finalOp finalWeight
  dsimp only
  rw [sum_mul]
  apply sum_congr rfl
  intro mode hm
  have ht := admitAll mode hm
  unfold finalFlags at ht
  simp only [emitTo,or_true,if_true,decide_true,ht,mul_one]
  rw [full_thin _ _ hl]
  rfl

#print axioms final_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
