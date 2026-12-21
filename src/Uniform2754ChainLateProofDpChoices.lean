import Uniform2754ChainLateProofDpActions

/-! Resolve one pending pair, then sum the available types of service. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

abbrev picks (n j t : ℕ) (h : Hist) := slotsOf n (resetCount j t h) h.live (pendingSize h)

abbrev ageAt (j t : ℕ) := t - (if t < startDate j then 0 else startDate j)

def costAt (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist)
    (a date dist size : ℕ) :=
  let r := rate date dist (decide (t < startDate j ∧ a = 1))
  if a = 1 then pooled n rate (resetBucket j t coarse h) date dist size r else r

def out (j t : ℕ) (h : Hist) (s added : ℕ) (pending extra fresh : Bool) (test : ℕ) : Output :=
  ⟨s,pending,resetCount j t h + added,
    stepFlags (startDate j) (base j) t h.live h.flags extra fresh,test⟩

variable (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist)
    (i mode : ℕ) (f : Output → ℚ)

def joined (i mode : ℕ) := i + if mode = 2 then 1 else 0

def noFresh :=
  let serves := h.pending && mode = 0
  if serves || h.live ≠ 0 then
    f (out j t h (joined i mode) 0 false h.pending false
      (if !serves && i = h.live && 0 < h.live && h.live ≤ 3 then 2 else 3))
  else 0

def directChoices (a : ℕ) :=
  let s := joined i mode
  let l := picks n j t h a
  let pool := costAt n j t coarse rate h
  let fc := pool a t 1024 l
  let cc := pool a t 2049 l
  let rebate := rebated j (base j) t h.flags
  if a = 1 || 9 ≤ ageAt j t then
    (l * (cc + fc) / 2) * f (out j t h s a false h.pending true 3) +
    (l * fc * (if rebate && !h.pending then 1/2 else 1)) * f (out j t h s a false true true 0) +
    (l * cc / 2) * f (out j t h (s+1) a false h.pending true 1)
  else 0

def pairChoices (a c : ℕ) :=
  let l := picks n j t h a
  let drop := if a = c then 1 else 0
  let sz := picks n j t h c - drop
  let pool := costAt n j t coarse rate h
  if (c = 1 || 8 ≤ ageAt j t) && drop < picks n j t h c then
    ((l:ℚ) * sz * pool a (t+1) 1024 l * pool c (t+1) 1023 sz) *
      f (out j t h (joined i mode) (a+c) true h.pending true 3)
  else 0

def choices :=
  noFresh j t h i mode f +
  ∑ a ∈ range 2, if picks n j t h a = 0 then 0 else
    directChoices n j t coarse rate h i mode f a +
    if i = h.live && (a = 1 || 8 ≤ ageAt j t) then
      ∑ c ∈ range 2, pairChoices n j t coarse rate h i mode f a c
    else 0

theorem action_choices (w : ℚ) :
    actions n j t coarse rate h i w f =
      ∑ m ∈ range (if h.pending then 3 else 1),
        (w * (if h.pending then pairWeight (rebated j (base j) t h.flags) m else 1)) *
          choices n j t coarse rate h i m f := by
  unfold actions choices noFresh directChoices pairChoices
  dsimp only
  apply sum_congr rfl
  intro m _
  generalize w * (if h.pending then pairWeight (rebated j (base j) t h.flags) m else 1) = v
  have pass (p : Prop) [Decidable p] (x y : ℚ) : v * (if p then x else y) =
      if p then v*x else v*y := by split <;> rfl
  simp only [mul_add v,mul_sum,pass,mul_zero,←mul_assoc,div_eq_mul_inv,
    out,joined,picks,ageAt,costAt]

#print axioms action_choices
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
