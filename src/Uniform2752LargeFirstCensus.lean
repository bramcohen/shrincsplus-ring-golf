import Uniform2752LargeFirstTicketRecords

/-! Index the physical terms by the tapes, mask and near label.
Drop zero terms before asking for the tape and support conditions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

section
variable {V M L : Type} [Fintype V] [Fintype M] [Fintype L]
  [DecidableEq V] [DecidableEq M] (w : V → M → L → ℚ)

def liveRows := univ.filter fun i : V × M × L => w i.1 i.2.1 i.2.2 ≠ 0

theorem live_sum (f : V → M → L → ℚ) :
    (∑ i ∈ liveRows w, w i.1 i.2.1 i.2.2 * f i.1 i.2.1 i.2.2) =
      ∑ v, ∑ m, ∑ l, w v m l * f v m l := by
  unfold liveRows
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
  dsimp only
  by_cases h : w v m l = 0 <;> simp [h]

theorem live_group (v : V) (m : M) :
    (∑ i ∈ liveRows w with i.1 = v ∧ i.2.1 = m, w i.1 i.2.1 i.2.2) =
      ∑ l, w v m l := by
  rw [sum_filter]
  have h := live_sum w (fun x y _ => if x = v ∧ y = m then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [h,sum_eq_single v]
  · rw [sum_eq_single m]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

theorem live_charge (m : M) (f : V → L → ℚ) :
    (∑ i ∈ liveRows w with m = i.2.1, w i.1 i.2.1 i.2.2 * f i.1 i.2.2) =
      ∑ v, ∑ l, w v m l * f v l := by
  rw [sum_filter]
  have h := live_sum w (fun x y l => if m = y then f x l else 0)
  simp only [mul_ite,mul_zero] at h
  rw [h]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single m]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end

variable {L : Type} [Fintype L] {k : Fin 3} {q : ℕ}
abbrev Weights (k : Fin 3) (q : ℕ) (L : Type) :=
  (Fin q → Tape45 (Event.width k)) → (Fin 11 → Miss) → L → ℚ

structure Census (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (r : Ticket) (c : Change) (front : ℚ) (w : Weights k q L)
    (labels : L → Fin 11 → Option (Fin q)) : Prop where
  nonneg : ∀ v M l, 0 ≤ w v M l
  counts : ∀ v M l, w v M l ≠ 0 → tapeCounts (bundle45 k v) (Event.path k r) t
  fits : ∀ v M l, w v M l ≠ 0 → ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
    (∀ a, labels l z = some a → a ∈ freshSet C) ∧
    (labels l z).map (turn C) = compulsory c z ∧
    ∀ a ∈ freshSet C, turn C a ∈ ((p.rates k).law z).support
  budget : ∀ x, let N := p.historyMask k t (Event.path k r) c x
    p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
    (∑ v, ∑ l, w v N l * (p.copies k t r v c (labels l) x : ℚ)) ≤
      (Fintype.card (Moves t c) : ℚ) * front *
        ((∏ z, p.directionFee k j t c z (N z)) * p.shiftFactor k q t n)

namespace Census
variable {p : Tariff} {j : ℕ} {t : Timeline} {n : ℕ} {r : Ticket} {c : Change}
  {front : ℚ} {w : Weights k q L} {labels : L → Fin 11 → Option (Fin q)}
  (h : Census p k q j t n r c front w labels)

def records : Records p k q j t n r c front where
  I := (Fin q → Tape45 (Event.width k)) × (Fin 11 → Miss) × L
  D := liveRows w
  v := Prod.fst
  labels i := labels i.2.2
  M i := i.2.1
  weight i := w i.1 i.2.1 i.2.2
  weight0 i _ := h.nonneg ..
  counts i hi := h.counts _ _ _ (mem_filter.mp hi).2
  fits i hi := h.fits _ _ _ (mem_filter.mp hi).2
  budget := by
    intro x N hx
    rw [live_charge w N (fun v l => (p.copies k t r v c (labels l) x : ℚ))]
    exact h.budget x hx

theorem grouped (v : Fin q → Tape45 (Event.width k)) (M : Fin 11 → Miss) :
    h.records.grouped v M = ∑ l, w v M l := live_group w v M

end Census
#print axioms live_sum
#print axioms live_group
#print axioms live_charge
#print axioms Census.grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
