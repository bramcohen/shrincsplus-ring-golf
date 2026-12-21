import Uniform2754ChainLateProofDpRecord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! Separate the choices of activation from the survivor and mask averaging. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset

structure Output where
  live : ℕ
  pending : Bool
  count : ℕ
  flags : ℕ
  test : ℕ
deriving DecidableEq

def pendingSize (h : Hist) := if h.pending then 1 else 0

def resetBucket (j t : ℕ) (coarse : Bool) (h : Hist) :=
  if t = startDate j then
    if coarse then 7 else min 7 ((h.count - h.live - 2*pendingSize h + 1)/2)
  else h.bucket

def resetCount (j t : ℕ) (h : Hist) :=
  if t = startDate j then h.live + 2*pendingSize h else h.count

variable (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist)

def actions (i : ℕ) (scale : ℚ) (f : Output → ℚ) : ℚ :=
  let count := resetCount j t h
  let k := h.live
  let slots := slotsOf n count k (pendingSize h)
  let age := t - (if t < startDate j then 0 else startDate j)
  let pool := fun (a date dist size : ℕ) =>
    let r := rate date dist (decide (t < startDate j ∧ a = 1))
    if a = 1 then pooled n rate (resetBucket j t coarse h) date dist size r else r
  let rebate := rebated j (base j) t h.flags
  let fire := fun (s added : ℕ) (pending extra fresh : Bool) (test : ℕ) (w : ℚ) =>
    w * f ⟨s,pending,count+added,stepFlags (startDate j) (base j) t k h.flags extra fresh,test⟩
  ∑ mode ∈ range (if h.pending then 3 else 1),
    let serves := h.pending && mode = 0
    let s := i + (if mode = 2 then 1 else 0)
    let w := scale * (if h.pending then pairWeight rebate mode else 1)
    (if serves || k ≠ 0 then
      fire s 0 false h.pending false (if !serves && i = k && 0 < k && k ≤ 3 then 2 else 3) w
     else 0) +
    ∑ a ∈ range 2,
      (if slots a = 0 then 0 else
        let v1 := w * (slots a : ℚ)
        let fc := pool a t 1024 (slots a)
        let cc := pool a t 2049 (slots a)
        let ii := pool a (t+1) 1024 (slots a)
        (if a = 1 || 9 ≤ age then
          fire s a false h.pending true 3 (v1 * (cc + fc) / 2) +
          fire s a false true true 0 (v1 * fc * (if rebate && !h.pending then 1/2 else 1)) +
          fire (s+1) a false h.pending true 1 (v1 * cc / 2)
         else 0) +
        (if i = k && (a = 1 || 8 ≤ age) then
          ∑ c ∈ range 2,
            (let drop := if a = c then 1 else 0
             if (c = 1 || 8 ≤ age) && drop < slots c then
               let sz := slots c - drop
               let oc := pool c (t+1) 1023 sz
               fire s (a+c) true h.pending true 3 (v1 * (sz : ℚ) * ii * oc)
             else 0)
         else 0))

theorem actions_scale (i : ℕ) (s w : ℚ) (f : Output → ℚ) :
    actions n j t coarse rate h i (s*w) f =
      s * actions n j t coarse rate h i w f := by
  have ite_s (p : Prop) [Decidable p] (x y : ℚ) : s * (if p then x else y) =
      if p then s*x else s*y := by split <;> rfl
  simp only [actions,mul_sum,mul_add s,ite_s,mul_zero,mul_assoc,div_eq_mul_inv]

theorem actions_mul (i : ℕ) (w a : ℚ) (f : Output → ℚ) :
    actions n j t coarse rate h i w (fun o => a * f o) =
      a * actions n j t coarse rate h i w f := by
  have ite_a (p : Prop) [Decidable p] (x y : ℚ) : a * (if p then x else y) =
      if p then a*x else a*y := by split <;> rfl
  have move (x : ℚ) (o : Output) : x * (a * f o) = a * (x * f o) := mul_left_comm _ _ _
  simp only [actions,mul_sum,mul_add,ite_a,mul_zero,move]

#print axioms actions_scale
#print axioms actions_mul
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
