import Mathlib.Data.List.Basic

/-! ReaderIssueBuckets2752 §3. Local frame proofs for one more value
compose by height. Only a child with a smaller height can be demanded.
The request relation describes successful calls, including a permissible
pause while preserving the suspended frame. -/
namespace Uniform2752.Reuse.Mask.LogRows
set_option autoImplicit false

structure Frames (Node State Value : Type) where
  height : Node → ℕ
  child : Node → Node → Prop
  lower : ∀ i j, child i j → height j < height i
  ref : Node → List Value
  limit : Node → ℕ
  room : ∀ i, (ref i).length ≤ limit i
  ready : Node → ℕ → State → Prop
  request : Node → State → Value → State → Prop

namespace Frames
variable {N S V : Type} (f : Frames N S V)

def Next (i : N) := ∀ n s x, f.ready i n s → (f.ref i)[n]? = some x →
  ∃ t, f.request i s x t ∧ f.ready i (n+1) t

/-- One local request with the child induction hypotheses available.
At a tip the premise on children is vacuous. -/
def Local := ∀ i, (∀ j, f.child i j → f.Next j) →
  ∀ n s x, f.ready i n s → n < f.limit i → (f.ref i)[n]? = some x →
    ∃ t, f.request i s x t ∧ f.ready i (n+1) t

theorem by_height (step : f.Local) (i : N) : f.Next i := by
  suffices ∀ k j, f.height j < k → f.Next j from this _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    intro j h n s x live e
    have lt : n < (f.ref j).length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at e
      cases e
    exact step j (fun z hz => ih z (by have := f.lower j z hz; omega)) n s x live
      (Nat.lt_of_lt_of_le lt (f.room j)) e

inductive Served (i : N) (s : S) : List V → S → Prop where
  | nil : Served i s [] s
  | snoc {xs u x t} : Served i s xs u → f.request i u x t → Served i s (xs ++ [x]) t

theorem supply (step : f.Local) {i : N} {s : S} (start : f.ready i 0 s)
    (n : ℕ) (le : n ≤ (f.ref i).length) :
    ∃ t, f.Served i s ((f.ref i).take n) t ∧ f.ready i n t := by
  induction n with
  | zero => exact ⟨s,.nil,start⟩
  | succ n ih =>
    obtain ⟨u,b,live⟩ := ih (by omega)
    have lt : n < (f.ref i).length := le
    obtain ⟨t,call,r⟩ := f.by_height step i n u _ live (List.getElem?_eq_getElem lt)
    rw [List.take_succ_eq_append_getElem lt]
    exact ⟨t,.snoc b call,r⟩

end Frames
end Uniform2752.Reuse.Mask.LogRows
