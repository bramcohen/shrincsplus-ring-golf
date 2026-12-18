import Uniform2754ChainLateProofOverlap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (k : Fin 3) (hn : 0<n) (hj : j<44)

def tally (p : Profile) (x : Ticket) (y : Bucket n) :=
  ∑ H ∈ overlaps k hn hj x p y, premiumFor k hn hj x H

theorem reprice (p : Profile) : census k hn hj p =
    Load.unitCap k * avg (fun x => avg (tally k hn hj p x)) := by
  unfold census
  simp_rw [regroup]
  rfl

theorem sumBound (p : Profile) (T : Ticket → Bucket n → Finset (Fin n → ℕ))
    (price : Ticket → Bucket n → (Fin n → ℕ) → ℚ)
    (nn : ∀ x y, ∀ t ∈ T x y, 0 ≤ price x y t)
    (eligible : ∀ x y, ∀ H ∈ overlaps k hn hj x p y, ends k hn hj x H ∈ T x y)
    (bound : ∀ x y, ∀ H ∈ overlaps k hn hj x p y,
      premiumFor k hn hj x H ≤ price x y (ends k hn hj x H)) :
    census k hn hj p ≤ Load.unitCap k *
      avg (fun x => avg (fun y => ∑ t ∈ T x y, price x y t)) := by
  rw [reprice]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  exact avgMono fun x => avgMono fun y =>
    stopsUpper k hn hj x p y _ _ (nn x y) (eligible x y) (bound x y)

theorem allEarlier {x : Ticket} {y : Bucket n} {p : Profile} {H : Region n}
    (h : H ∈ overlaps k hn hj x p y) :
    ∀ t < j, served k x y t := by
  obtain ⟨hh,hy⟩ := mem_filter.mp h
  have g := represents k hn hj x (mem_filter.mp hh).1
  exact g.2 y (by rw [g.1];exact hy)

theorem uncovered {x : Ticket} {y : Bucket n} {p : Profile}
    (h : ∃ t < j, ¬ served k x y t) :
    tally k hn hj p x y = 0 := by
  obtain ⟨t,ht,bad⟩ := h
  exact sum_eq_zero fun H m => (bad (allEarlier k hn hj m t ht)).elim
#print axioms sumBound
#print axioms uncovered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
