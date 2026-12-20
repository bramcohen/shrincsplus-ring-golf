import Uniform2754LatePrefixStep
import Uniform2754LatePrefixCompile
import Uniform2754LatePrefixCalendar

/-! Charge the rank tests of a completed block against the price of its
compact list of nonempty masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {u t : ℕ}

theorem helper_time {i : Fin n} (h : i ∈ (calendar k x y tr).helpers u) :
    u ≤ j ∧ (u < j → (calendar k x y tr).need u) ∧
    (u = j → (calendar k x y tr).miss u) := by
  simp only [calendar] at h ⊢
  split at h
  · rename_i g
    refine ⟨?_,fun lt => ⟨lt,.inl g⟩,fun e => ⟨e,g⟩⟩
    rcases g.2 with eq|⟨lt,_⟩ <;> omega
  · have hit := (mem_filter.mp h).2
    have lt : u < j := by
      by_contra no
      simp [sends,atTime,no] at hit
    exact ⟨lt.le,fun _ => ⟨lt,.inr ⟨i,hit⟩⟩,fun e => (lt.ne e).elim⟩

theorem last_date (b : Fin 11) (s : Fin 4) (eq : b.val = t/4)
    (le : t ≤ j) (close : closing ⟨Event.width k,n,j⟩ t = true) :
    s ∈ dates (if t == j then 2^(t%4) else 0) ↔ date b s = j := by
  simp only [closing,Bool.or_eq_true,beq_iff_eq] at close
  unfold date
  split
  · rename_i e
    simp only [beq_iff_eq] at e
    simp [Nat.testBit_two_pow]
    omega
  · rename_i e
    simp only [beq_iff_eq] at e
    rw [dates_zero]
    simp only [notMem_empty,false_iff]
    omega

theorem block_price (b : Fin 11) (eq : b.val = t/4)
    (le : t ≤ j) (close : closing ⟨Event.width k,n,j⟩ t = true)
    (l : List ℕ) (f : Fin l.length ↪ Fin n)
    (copy : ∀ i, (calendar k x y tr).tests.eligible b (f i) = marksOf l i)
    (rest : ∀ i, i ∉ Set.range f → (calendar k x y tr).tests.eligible b i = ∅) :
    let q := (calendar k x y tr).tests
    price (digitTest b.val) (q.eligible b) (q.required b) (q.forbidden b) ≤
      (rankPrice t (t == j) l : ℚ) / unit := by
  dsimp only
  let _ : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
  rw [restrict_price _ _ _ _ _ f copy rest,eq]
  apply compact_test
  · rintro s ⟨i,h⟩ off
    rw [←copy] at h
    have info := helper_time (mem_filter.mp h).2
    have ne := mt (last_date (k:=k) b s eq le close).mpr off
    exact mem_filter.mpr ⟨mem_univ _,info.2.1 (lt_of_le_of_ne info.1 ne)⟩
  · rintro s ⟨i,h⟩ onDate
    rw [←copy] at h
    have info := helper_time (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,info.2.2 ((last_date (k:=k) b s eq le close).mp onDate)⟩

#print axioms block_price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
