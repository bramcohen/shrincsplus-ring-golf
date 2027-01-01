import Uniform2752LargeFirstPayments
import Alias29PathWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

def misses (center same : Fin 4 → Prop) (t y : Digits) : Miss :=
  univ.filter fun i => center i → same i ∧ y i < t i

theorem stops_eq (center same : Fin 4 → Prop) (t y : Digits) (r : ℕ) (d : Fin 4)
    (live : ∀ i, center i ↔ r ≤ i.val ∧ i.val ≤ d.val)
    (follow : ∀ i, center i → (same i ↔ i.val < d.val)) :
    misses center same t y = (stops r t y d).miss := by
  ext i
  simp only [misses,stops,mem_filter,mem_univ,true_and]
  by_cases h : center i
  · have hi := (live i).mp h
    rw [imp_iff_right h,follow i h]
    simp [not_lt.mpr hi.1,not_lt.mpr hi.2]
  · have hi := mt (live i).mpr h
    simp only [h,false_implies,true_iff]
    omega

theorem stays_eq (center same : Fin 4 → Prop) (t y : Digits) (r : ℕ)
    (live : ∀ i, center i ↔ r ≤ i.val)
    (follow : ∀ i, center i → same i) :
    misses center same t y = (stays r t y).miss := by
  ext i
  simp only [misses,stays,mem_filter,mem_univ,true_and]
  by_cases h : center i
  · have hi := (live i).mp h
    simp [h,follow i h,not_lt.mpr hi]
  · have hi := mt (live i).mpr h
    simp [h,lt_of_not_ge hi]

def allMiss {L : Type} (center same : L → Fin 4 → Prop)
    (t : Digits) (y : L → Digits) : Miss :=
  univ.filter fun i => ∀ l, i ∈ misses (center l) (same l) t (y l)

theorem unresolved {L : Type} (center same : L → Fin 4 → Prop)
    (t : Digits) (y : L → Digits) (i : Fin 4) :
    i ∈ allMiss center same t y ↔
      ¬ ∃ l, center l i ∧ (¬ same l i ∨ t i ≤ y l i) := by
  simp [allMiss,misses,not_or]

def digitsAt (z : Fin 11) (x : Fin (Paths.radix z.val)) : Digits :=
  fun i => ⟨Paths.digitAt z.val x (4*z.val+i.val),Nat.mod_lt _ (by decide : 0 < 16)⟩

def letterAt (z : Fin 11) (x : Fin (Paths.radix z.val)) : Letter :=
  ⟨digitsAt z x,1⟩

def alphabet (z : Fin 11) := List.ofFn (letterAt z)

theorem alphabet_size (z : Fin 11) :
    ((alphabet z).map Letter.mult).sum = Paths.radix z.val := by
  rw [alphabet,List.map_ofFn,List.sum_ofFn]
  simp [Function.comp,letterAt]

def table (z : Fin 11) (support : Miss) (price : Fin 8 → ℕ) :=
  makeLaw (alphabet z) (by rw [alphabet_size]; exact (Paths.limits _).1) support price

theorem table_realized (z : Fin 11) (support : Miss) (price : Fin 8 → ℕ) :
    realized (alphabet z) (table z support price) :=
  ⟨by rw [alphabet_size]; exact (Paths.limits _).1,rfl⟩

def ticketDigits (z : Fin 11) (r : Ticket) := digitsAt z ((Paths.splitRanks r.2).1 z)

theorem ticket_digits (z : Fin 11) (r : Ticket) (i : Fin 4) :
    Event.digits r (4*z.val+i.val) = (ticketDigits z r i).val :=
  Paths.ordinaryAt _ _ z (by omega)

def centered (k : Fin 3) (z : Fin 11) (r x : Ticket) (i : Fin 4) :=
  (Event.path k x).site (4*z.val+i.val) = (Event.path k r).site (4*z.val+i.val)

def following (k : Fin 3) (z : Fin 11) (r x : Ticket) (i : Fin 4) :=
  (Event.path k x).dir (4*z.val+i.val) = (Event.path k r).dir (4*z.val+i.val)

theorem ticket_mask {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11) :
    rawMask (unpaid k a r) z = allMiss (centered k z r ∘ a) (following k z r ∘ a)
      (ticketDigits z r) (ticketDigits z ∘ a) := by
  ext i
  rw [unresolved,rawMask,mem_filter,and_iff_right (mem_univ _)]
  simp only [unpaid,paidAt,Function.comp_apply,ticket_digits,Fin.le_def]
  rfl

end Rank

#print axioms Rank.stops_eq
#print axioms Rank.stays_eq
#print axioms Rank.table_realized
#print axioms Rank.ticket_mask
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
