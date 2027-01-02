import SourceWideDigit2752

/-! SourceLean2752.md, Wide Walk rows without basis emissions. -/
namespace RetainPacked2752.WideRow
open Finset RetainBatch2752
open Products (add_eq)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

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

#print axioms single_value
#print axioms send_value
#print axioms oneTag_eq
#print axioms wideEmit_eq
end RetainPacked2752.WideRow
