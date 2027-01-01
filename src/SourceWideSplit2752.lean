import SourceWideFallback2752

/-! SourceLean2752.md, Wide Walk rows without basis emissions. -/
namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

def pairTag (q c : ℕ) (w : State) (h : Bool) (t : Fin 4) (A B : ℕ) :=
  if A = 0 then scale (2^590) (emitTag q c w h t B)
  else if B = 0 then emitTag q c w h t A
  else concat (fun s => single (h, step w q c s (if s=c then 0 else t.val))
      (read 1363 s A + 2^590 * read 1363 s B)) (c+1)

theorem pairTag_eq (F : Output → ℕ) (q c : ℕ) (w : State) (h : Bool)
    (t : Fin 4) (A B : ℕ) :
    value F (pairTag q c w h t A B) =
    value F (emitTag q c w h t A) + 2^590 * value F (emitTag q c w h t B) := by
  by_cases ha : A = 0
  · simp [pairTag, ha, scale_eq, emitTag, value]
  by_cases hb : B = 0
  · simp [pairTag, ha, hb, emitTag, value]
  simp only [pairTag, ha, hb, if_false, emitTag, concat_eq, add_eq, single_value,
    add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

def pairEmit (q c : ℕ) (w : State) (m : ℕ) (A B : Words) :=
  let part := fun h =>
    let f := fun t => pairTag q c w h t (A h t) (B h t)
    f 0 ++ f 1 ++ f 2 ++ f 3
  scale m (part true ++ part false)

theorem pairEmit_eq (F : Output → ℕ) (q c : ℕ) (w : State) (m : ℕ) (A B : Words) :
    value F (pairEmit q c w m A B) =
    value F (emit q c w m A) + 2^590 * value F (emit q c w m B) := by
  simp only [pairEmit, emit, scale_eq, append_eq, pairTag_eq, mul_add, mul_left_comm]
  ac_rfl

def pairRow (u b q n : ℕ) (w : State) (i j : Bool) (V : Vec) :=
  pairEmit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
    (cachedBill u b w.k n i j (fun e => V e % 2^590))
    (cachedBill u b w.k n i j (fun e => V e / 2^590))

def jointVec (u b q : ℕ) (a : Row) (V : Vec) :=
  if a.k+a.x+a.n ≤ q ∧ fitsVec V (2^590) (a.n+1) ≠ true ∧
      fitsVec V (2^1180-1) (a.n+1) = true then
    pairRow u b q a.n a.window a.inc a.seen V
  else wideVec u b q a V

theorem jointVec_eq (F : Output → ℕ) (u b q : ℕ) (a : Row) (V : Vec) :
    value F (jointVec u b q a V) = value F (cachedVec u b q a V) := by
  unfold jointVec
  split
  next h =>
    rw [pairRow, pairEmit_eq, cachedVec, if_pos h.1, if_neg h.2.1, if_pos h.2.2,
      cachedSplit, append_eq, scale_eq]
    rfl
  next => exact wideVec_eq F u b q a V

#print axioms pairTag_eq
#print axioms pairEmit_eq
#print axioms jointVec_eq
end RetainPacked2752.WideRow
