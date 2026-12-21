import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
/-!
# One step of the coordinated census DP

w5's census fold prices a sum over coordinated service histories.  This file states one step of
it as an operator on a continuation, in the shape bramcohen-w6 asked for: `stepOp` takes any
`cont : Hist → ℚ` and returns the value at the previous date, so pointwise domination of the
continuation composes through the step, and the final date is a separate operator whose
continuation is the indicator of the requested profile.

The history is the six components the fold keeps:

* `live`, the centred lanes still alive;
* `pending`, a pair being processed at the next date;
* `count`, the lanes ever retained before the reset date and the recent ones after it;
* `flags`, four bits, the low three marking an extra in each older block and the top bit marking
  a current lane;
* `liveMasks` and `deadMasks`, the eligibility masks of this block, kept apart because only a
  live lane can be eligible again later, and cleared at a block boundary when the joint rank
  price is charged;
* `bucket`, the pre-reset inactive count rounded to `0,2,4,…,12` or to all of them, which decides
  how many uncounted lanes pay the virgin point rate.

`rate` and `price` are parameters, not definitions: `rate` is w6's
`max virginRate (if virgin ∨ t < 9 then 0 else 1 / returnDen)` and `price` is the normalized
joint inclusion-exclusion of `Alive.RankMask`.  Keeping them abstract is what lets this file be
checked on its own, and lets w6 instantiate them with the public definitions.

This is a transliteration of a fold that was checked field by field against w5's reference on
`16,10,26` and on the worst row `64,28,33`, to a worst relative difference of 1.3e-14.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace CensusDp

/-- A coordinated service history, the state of the census fold. -/
structure Hist where
  live : ℕ
  pending : Bool
  count : ℕ
  flags : ℕ
  liveMasks : List ℕ
  deadMasks : List ℕ
  bucket : ℕ
deriving DecidableEq, Repr

/-- The flag bit of the block that holds date `t`, for a current block starting at `b`. -/
def blockBit (b t : ℕ) : ℕ := (t + 12 - b) / 4

/-- The eligibility mask of date `t` inside its block. -/
def dateMask (t : ℕ) : ℕ := 2 ^ (t % 4)

/-- How many lanes of a pool pay the stale rate rather than the virgin rate. -/
def staleCount (n bucket : ℕ) : ℕ := if bucket = 7 then n else 2 * bucket

/-- A pool's rate, averaged between the lanes that may return and the uncounted ones. -/
def pooled (n : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (bucket date dist size : ℕ) (r : ℚ) : ℚ :=
  let stale := staleCount n bucket
  if size ≤ stale then r
  else ((stale : ℚ) * r + (size - stale : ℕ) * rate date dist true) / size

/-- The weight of keeping `kept` of the previously live masks and `anonymous` unnamed survivors. -/
def thinWeight (k oldLive survivors kept : ℕ) : ℚ :=
  if survivors < kept ∨ survivors - kept > k - oldLive then 0
  else (Nat.choose (k - oldLive) (survivors - kept) : ℚ) / (Nat.choose k survivors : ℚ)

/-- The masks after a step: the kept ones stay live and the rest depart.  The step's own date is
recorded on a lane that is eligible today but departs, so it cannot be eligible again in this
block (`test = 0`), on a fresh lane that stays live (`test = 1`), or on every live lane with the
live count padded up to `pad` (`test = 2`).  None of these is a failure: the only failure is the
final date's own mask, which the price imposes when `last` is true. -/
def stepMasks (mask test pad : ℕ) (kept dead : List ℕ) : List ℕ × List ℕ :=
  match test with
  | 0 => (kept, mask :: dead)
  | 1 => (mask :: kept, dead)
  | 2 =>
    let marked := kept.map (fun m => m ||| mask)
    (marked ++ List.replicate (pad - marked.length) mask, dead)
  | _ => (kept, dead)

/-- The subsets of the live masks, as the pairs of kept and departed lanes.  This is a list and
not a finite set on purpose: two lanes can carry the same mask, and the fold counts the two
subsets that keep one of them separately. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | m :: ms => (splits ms).flatMap fun p => [(m :: p.1, p.2), (p.1, m :: p.2)]

theorem splits_length : ∀ l : List ℕ, (splits l).length = 2 ^ l.length
  | [] => rfl
  | m :: ms => by
    simp [splits, List.length_flatMap, splits_length ms, Nat.pow_succ, Nat.mul_comm]

/-- Sort both mask lists, so that histories differing only in the order of equal masks are one
state.  The reference fold sorts in the same places, when it packs the masks. -/
def normalize (h : Hist) : Hist :=
  { h with liveMasks := h.liveMasks.mergeSort (fun a b => a ≤ b),
           deadMasks := h.deadMasks.mergeSort (fun a b => a ≤ b) }

/-- One branch of the step: charge the block price at a boundary, then hand the new history to
the continuation. -/
def emitTo (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ)
    (t j _b : ℕ) (k oldLive : ℕ) (live dead : List ℕ)
    (s : ℕ) (pending : Bool) (count flags bucket : ℕ)
    (test pad : ℕ) (w : ℚ) (survivors : ℕ) : ℚ :=
  w * (((splits live).map fun q =>
    thinWeight k oldLive survivors q.1.length *
      (let m := stepMasks (dateMask t) test pad q.1 (q.2 ++ dead)
       if t % 4 = 3 ∨ t = j then
         price m.1 m.2 t (decide (t = j)) *
           cont ⟨s, pending, count, flags, [], [], bucket⟩
       else cont (normalize ⟨s, pending, count, flags, m.1, m.2, bucket⟩))).sum)

/-- The flag bits after a step, given whether this step leaves an extra or a current lane. -/
def stepFlags (start b t k : ℕ) (flags : ℕ) (extra fresh : Bool) : ℕ :=
  if start ≤ t ∧ (extra ∨ (b ≤ t ∧ (k ≠ 0 ∨ fresh))) then flags ||| 2 ^ blockBit b t else flags

/-- Whether this step's extra is rebated, which it is when no release from its block can return
by the final date and the block has not already been charged. -/
def rebated (j b t : ℕ) (flags : ℕ) : Bool :=
  decide (j ≤ t + 8) && decide (flags &&& 2 ^ blockBit b t = 0)

/-- The weight of the three ways a pending pair resolves: service, no service without a join, and
no service with a join, rebated or not. -/
def pairWeight (rebate : Bool) (mode : ℕ) : ℚ :=
  if mode = 0 then (if rebate then 3/4 else 3)
  else (if rebate then 1/4 else 3/4)

/-- The pool sizes: the counted inactive lanes and the uncounted ones. -/
def slotsOf (n count live pending : ℕ) (a : ℕ) : ℕ :=
  if a = 0 then count - live - 2 * pending else n - count

/-- One step of the fold, before the final date, as an operator on a continuation. -/
def stepOp (n j t : ℕ) (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ) (h : Hist) : ℚ :=
  let b := j / 4 * 4
  let start := b - (if j % 4 < 2 then 12 else 8)
  let p := if h.pending then 1 else 0
  let bucket := if t = start then
      (if coarse then 7 else min 7 ((h.count - h.live - 2 * p + 1) / 2)) else h.bucket
  let count := if t = start then h.live + 2 * p else h.count
  let k := h.live
  let oldLive := h.liveMasks.length
  let slots := slotsOf n count k p
  let age := t - (if t < start then 0 else start)
  let raw := fun (a date dist : ℕ) => rate date dist (decide (t < start ∧ a = 1))
  let pool := fun (a date dist size : ℕ) =>
    if a = 1 then pooled n rate bucket date dist size (raw a date dist) else raw a date dist
  let rebate := rebated j b t h.flags
  let fire := fun (s added : ℕ) (pending extra fresh : Bool) (test pad : ℕ) (w : ℚ)
      (survivors : ℕ) =>
    emitTo price cont t j b k oldLive h.liveMasks h.deadMasks s pending (count + added)
      (stepFlags start b t k h.flags extra fresh) bucket test pad w survivors
  ∑ i ∈ Finset.range (k + 1),
    ∑ mode ∈ Finset.range (if h.pending then 3 else 1),
      let serves := h.pending && mode = 0
      let s := i + (if mode = 2 then 1 else 0)
      let w := (Nat.choose k i : ℚ) / 2 ^ k *
        (if h.pending then pairWeight rebate mode else 1)
      (if serves || k ≠ 0 then
        fire s 0 false h.pending false (if !serves && i = k && 0 < k && k ≤ 3 then 2 else 3) k w i
       else 0) +
      ∑ a ∈ Finset.range 2,
        (if slots a = 0 then 0 else
          let v1 := w * (slots a : ℚ)
          let fc := pool a t 1024 (slots a)
          let cc := pool a t 2049 (slots a)
          let ii := pool a (t + 1) 1024 (slots a)
          (if a = 1 || 9 ≤ age then
            fire s a false h.pending true 3 k (v1 * (cc + fc) / 2) i +
            fire s a false true true 0 k (v1 * fc * (if rebate && !h.pending then 1/2 else 1)) i +
            fire (s + 1) a false h.pending true 1 k (v1 * cc / 2) i
           else 0) +
          (if i = k && (a = 1 || 8 ≤ age) then
            ∑ c ∈ Finset.range 2,
              (let drop := if a = c then 1 else 0
               if (c = 1 || 8 ≤ age) && drop < slots c then
                 let sz := slots c - drop
                 let oc := if c = 1 then pooled n rate bucket (t + 1) 1023 sz (raw c (t + 1) 1023)
                   else raw c (t + 1) 1023
                 fire s (a + c) true h.pending true 3 k (v1 * (sz : ℚ) * ii * oc) i
               else 0)
           else 0))

/-- Whether a history admits the requested packed profile at the final date. -/
def admitsProfile (j b : ℕ) (live count flags : ℕ) (pi ph pz : ℕ) : Bool :=
  let cur := decide (flags &&& 8 ≠ 0) || decide (live ≠ 0)
  let high := (if flags &&& 2 ≠ 0 then 1 else 0) + (if flags &&& 4 ≠ 0 then 1 else 0) +
    (if cur then 1 else 0)
  let mid := if j % 4 = 0 && flags &&& 1 ≠ 0 then 1 else 0
  let lo := min count ((if cur then 1 else 0) + (if flags &&& 4 ≠ 0 then 1 else 0) +
    (if j = b && flags &&& 2 ≠ 0 then 1 else 0))
  decide (pi = count) && decide (lo ≤ ph) && decide (ph ≤ min high count) &&
    decide (pz ≤ min mid (count - ph))

/-- The final date, whose continuation is the indicator of the requested profile. -/
def finalOp (j : ℕ) (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (pi ph pz : ℕ) (h : Hist) : ℚ :=
  let b := j / 4 * 4
  let start := b - (if j % 4 < 2 then 12 else 8)
  let k := h.live
  let rebate := rebated j b j h.flags
  let cont := fun st : Hist =>
    if admitsProfile j b st.live st.count st.flags pi ph pz then (1 : ℚ) else 0
  ∑ mode ∈ Finset.range (if h.pending then 3 else 1),
    let s := k + (if mode = 2 then 1 else 0)
    let w := (1 : ℚ) / 2 ^ k * (if h.pending then pairWeight rebate mode else 1)
    emitTo price cont j j b k h.liveMasks.length h.liveMasks h.deadMasks s false h.count
      (stepFlags start b j k h.flags h.pending false) h.bucket
      (if 0 < k && k ≤ 3 then 2 else 3) k w k

end CensusDp
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
