import Uniform2754LatePrefixSlots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Counted lanes consist of the busy lanes and those with an
observation strictly after the last reset. Only idle lanes can be
activated, and the stale cap applies to every subpool of fresh lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} {r : Row} {s : State} {t : ℕ}

def phase (r : Row) (t : ℕ) := if t < r.start then 0 else r.start

def book (z : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) :=
  B ∪ univ.filter fun i => z < d i

def pool (C B : Finset (Fin n)) (fresh : Bool) := if fresh then univ \ C else C \ B

def staleSet (C : Finset (Fin n)) (d : Fin n → ℕ) := (univ \ C).filter fun i => 0 < d i

structure Inventory (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ) : Prop where
  lanes : r.lanes = n
  busy : s.busy = B.card
  count : s.count = (book (phase r t) B d).card
  few : (staleSet (book (phase r t) B d) d).card ≤ s.stale r

variable {B C : Finset (Fin n)} {d : Fin n → ℕ} {a : Bool} {i : Fin n}

theorem mem_book {z : ℕ} : i ∈ book z B d ↔ i ∈ B ∨ z < d i := by simp [book]

theorem book_sub (z : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) : B ⊆ book z B d :=
  fun _ hi => mem_book.mpr (.inl hi)

theorem pool_size (h : Inventory r t s B d) (a : Bool) :
    (pool (book (phase r t) B d) B a).card = s.slots r a := by
  cases a
  · simp only [pool,State.slots,Bool.false_eq_true,if_false,h.count,h.busy,
      card_sdiff_of_subset (book_sub _ _ _)]
  · simp [pool,State.slots,h.lanes,h.count,card_sdiff_of_subset (subset_univ _)]

theorem booked_age (mem : i ∈ pool (book (phase r t) B d) B false) :
    phase r t < d i := by
  obtain ⟨inBook,off⟩ := mem_sdiff.mp mem
  exact (mem_book.mp inBook).resolve_left off

theorem pool_rates (h : Inventory r t s B d)
    (sub : C ⊆ pool (book (phase r t) B d) B a) (date dist : ℕ) :
    ∑ i ∈ C, point r.width date dist (d i == 0) ≤ s.total r t a date dist C.card := by
  apply total_bound s r t date dist a C (fun i => 0 < d i)
  · intro i hi
    by_cases e : (a && decide (t < r.start)) = true
    · obtain ⟨rfl,lt⟩ : a = true ∧ t < r.start := by simpa using e
      have off := (mem_sdiff.mp (sub hi)).2
      have z : d i = 0 := by
        have := mt mem_book.mpr off
        simp [phase,lt] at this
        omega
      simp [z,lt]
    · rw [Bool.eq_false_iff.mpr e]
      cases (d i == 0)
      · exact le_rfl
      · exact point_mono _ _ _ _
  · intro _ i _ no
    rw [show d i = 0 by omega]
    exact le_rfl
  · rintro rfl
    exact le_trans (card_le_card (filter_subset_filter _ sub)) h.few

#print axioms pool_rates
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
