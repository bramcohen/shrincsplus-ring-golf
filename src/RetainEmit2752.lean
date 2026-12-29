import RetainPackedRows2752
import RetainBatch2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

abbrev Output := Bool × State

def priceAt (F : Price) (x : Output) := F x.1 true x.2

def single (x : Output) (a : Nat) : Batch Output :=
  if a = 0 then [] else [(x,a)]

theorem single_eq (F : Price) (x : Output) (a : Nat) :
    value (priceAt F) (single x a) = pay a (priceAt F x) := by
  by_cases h : a = 0 <;> simp [h, single, pay, value]

def concat {α : Type} (f : Nat → Batch α) : Nat → Batch α
  | 0 => []
  | n+1 => concat f n ++ f n

theorem concat_eq {α : Type} (F : α → Nat) (f : Nat → Batch α) (n : Nat) :
    value F (concat f n) = add (fun s => value F (f s)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat, append_eq, ih, add]

theorem state_eq (F : State → Nat) (w : State) : applyState F w = F w := by
  have val (n : Nat) (f : Nat → Nat) : withNat n f = f n := by cases n <;> rfl
  simp only [applyState, val]

def emitTag (q c : Nat) (w : State) (h : Bool) (t : Fin 4) (A : Nat) : Batch Output :=
  if A = 0 then [] else
    concat (fun s => single (h, step w q c s (if s=c then 0 else t.val))
      (read 1363 s A)) (c+1)

theorem emitTag_eq (F : Price) (q c : Nat) (w : State) (h : Bool) (t : Fin 4) (A : Nat) :
    value (priceAt F) (emitTag q c w h t A) = tagCost q c w (F h true) t A := by
  by_cases ha : A = 0
  · simp [emitTag, tagCost, ha, value]
  · simp only [emitTag, tagCost, if_neg ha, concat_eq, single_eq, state_eq, priceAt]

def emit (q c : Nat) (w : State) (multiplier : Nat) (word : Bool → Fin 4 → Nat) :=
  let part := fun h =>
    let f := fun t => emitTag q c w h t (word h t)
    f 0 ++ f 1 ++ f 2 ++ f 3
  scale multiplier (part true ++ part false)

theorem emit_eq (F : Price) (q c : Nat) (w : State) (m : Nat) (word : Bool → Fin 4 → Nat) :
    value (priceAt F) (emit q c w m word) =
      m * (tags (fun t => tagCost q c w (F true true) t (word true t)) +
           tags (fun t => tagCost q c w (F false true) t (word false t))) := by
  simp only [emit, scale_eq, append_eq, emitTag_eq, tags]

def emitRow (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  emit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
    (rowBill u b w.k n i j V)

theorem emitRow_eq (F : Price) (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :
    value (priceAt F) (emitRow u b q n w i j V) = rowCost u b q n w i j V F :=
  emit_eq F q (w.k+n) w _ (rowBill u b w.k n i j V)

def emitSplit (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  emitRow u b q n w i j (fun e => V e % 2^590) ++
    scale (2^590) (emitRow u b q n w i j (fun e => V e / 2^590))

theorem emitSplit_eq (F : Price) (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :
    value (priceAt F) (emitSplit u b q n w i j V) = splitCost u b q n w i j V F := by
  rw [emitSplit, append_eq, scale_eq, emitRow_eq, emitRow_eq, splitCost]

def emitCost (u b q : Nat) (w : State) (i j : Bool) (M : Nat → Nat) (n : Nat) :
    Batch Output :=
  if w.k+w.x+n ≤ q then
    emit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
      (bill 5 u b q w.k i j M n)
  else []

theorem emitCost_eq (F : Price) (u b q : Nat) (w : State) (i j : Bool) (M : Nat → Nat)
    (n : Nat) : value (priceAt F) (emitCost u b q w i j M n) = cost 5 u b q w i j M F n := by
  unfold emitCost cost
  split
  · rw [emit_eq]
  · rfl

end RetainPacked2752
