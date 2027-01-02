import SourceWideDigit2752

namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option exponentiation.threshold 16000

set_option maxHeartbeats 1600000

def send (q c : ℕ) (w : State) (h : Bool) (t : Fin 4) (b A : ℕ) :=
  if A = 0 then [] else
    concat (fun s => single (h, step w q c s (if s=c then 0 else t.val))
      (read b s A)) (c+1)

theorem single_value (F : Output → ℕ) (x : Output) (a : ℕ) :
    value F (single x a) = a * F x := by
  by_cases e : a=0 <;> simp [single,e,value]

theorem send_value (F : Output → ℕ) (q c : ℕ) (w : State) (h : Bool) (t : Fin 4)
    (b A : ℕ) : value F (send q c w h t b A) =
    ∑ s ∈ range (c+1), read b s A * F (h, step w q c s (if s=c then 0 else t.val)) := by
  by_cases e : A=0
  · simp [send, e, value, read]
  · simp only [send, if_neg e, concat_eq, add_eq, single_value]

def oneTag (q c : ℕ) (w : State) (h : Bool) (t : Fin 4) (n : ℕ) (V W : Vec) :=
  send q c w h t (stride n c V) (collected n c V W)

theorem oneTag_eq (F : Output → ℕ) (q c : ℕ) (w : State) (h : Bool) (t : Fin 4)
    (n : ℕ) (V W : Vec) :
    value F (oneTag q c w h t n V W) =
      ∑ e ∈ range (n+1), V e * value F (emitTag q c w h t (W e)) := by
  have old (A : ℕ) : emitTag q c w h t A = send q c w h t 1363 A := rfl
  simp only [oneTag, old, send_value, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [read_collected _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hs)), Finset.sum_mul]
  simp only [mul_assoc]

abbrev Words := Bool → Fin 4 → ℕ

def wideEmit (q c : ℕ) (w : State) (m n : ℕ) (V : Vec) (W : ℕ → Words) :=
  let part := fun h =>
    let f := fun t => oneTag q c w h t n V (fun e => W e h t)
    f 0 ++ f 1 ++ f 2 ++ f 3
  scale m (part true ++ part false)

theorem wideEmit_eq (F : Output → ℕ) (q c : ℕ) (w : State) (m n : ℕ)
    (V : Vec) (W : ℕ → Words) :
    value F (wideEmit q c w m n V W) =
      ∑ e ∈ range (n+1), V e * value F (emit q c w m (W e)) := by
  simp only [wideEmit, emit, scale_eq, append_eq, oneTag_eq, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_add, mul_left_comm]

def rowWord (u b k n : ℕ) (i j : Bool) (e : ℕ) : Words :=
  fun h t => if n ≤ 5 then cacheLane u b k e (n-e) i j h t
    else matrix true u b e (n-e) i j h t.val * stretch b k

theorem basis_sum (f : ℕ → ℕ) (n e : ℕ) (he : e ≤ n) :
    add (fun a => pay (basis e a) (f a)) (n+1) = f e := by
  rw [add_eq, Finset.sum_eq_single_of_mem e (mem_range.mpr (by omega))]
  · simp [basis, pay]
  · intro a _ ha
    simp [basis, pay, ha]

theorem basis_word (u b k n : ℕ) (i j : Bool) (e : ℕ) (he : e ≤ n) :
    rowWord u b k n i j e = cachedBill u b k n i j (basis e) := by
  funext h t
  unfold rowWord cachedBill
  split
  · exact (basis_sum (fun a => cacheLane u b k a (n-a) i j h t) n e he).symm
  · exact congrArg (fun x => x * stretch b k)
      (basis_sum (fun a => matrix true u b a (n-a) i j h t.val) n e he).symm

def wideVec (u b q : ℕ) (a : Row) (V : Vec) :=
  if a.k+a.x+a.n ≤ q ∧ fitsVec V (2^590) (a.n+1) ≠ true ∧
      fitsVec V (2^1180-1) (a.n+1) ≠ true then
    wideEmit q (a.k+a.n) a.window
      ((den u b)^(q-a.n) * (16*Alias29.FastRows.radix b)^(q-(a.k+a.n)))
      a.n V (rowWord u b a.k a.n a.inc a.seen)
  else cachedVec u b q a V

theorem wideVec_eq (F : Output → ℕ) (u b q : ℕ) (a : Row) (V : Vec) :
    value F (wideVec u b q a V) = value F (cachedVec u b q a V) := by
  unfold wideVec
  split
  next h =>
    rw [wideEmit_eq, cachedVec, if_pos h.1, if_neg h.2.1, if_neg h.2.2, concat_eq, add_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [scale_eq, basis_word _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp he))]
    rfl
  next => rfl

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

end RetainPacked2752.WideRow
