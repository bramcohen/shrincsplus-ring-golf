import Uniform2752LargeFirstReadPrice
import Uniform2752LargeFirstAllowance
import Uniform2752LargeFirstRecordedBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

section
variable {L : Type} [Fintype L] (p : Tariff) (k : Fin 3) (q j : ℕ)
    (t : Timeline) (n : ℕ) (r : Ticket) (c : Change) (front : ℚ)
    (w : Weights k q L) (labels : L → Fin 11 → Option (Fin q))

def readBudget : Prop :=
  ∀ x, let N := p.historyMask k t (Event.path k r) c x
    p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
    (∑ v, ∑ l, w v N l * ∏ z, (p.blockReads k t r v c (labels l) x z : ℚ)) ≤
      front * ((∏ z, p.readPrice k j t c z (N z)) * p.shiftFactor k q t n)

theorem allowance_of_reads (h : p.readBudget k q j t n r c front w labels) :
    p.allowance k q j t n r c front w labels := by
  intro x N hx
  have le := mul_le_mul_of_nonneg_left (h x hx)
    (Nat.cast_nonneg (α := ℚ) (Fintype.card (Pads t c)))
  refine le_trans (le_of_eq ?_) (le.trans_eq ?_)
  · rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [copies_reads,← pad_volume,Nat.cast_mul,Nat.cast_prod]
    ac_rfl
  rw [mul_left_comm _ front,← mul_assoc (Fintype.card (Pads t c) : ℚ),← moves_price]
  ac_rfl
end

variable {L : Type} [Fintype L] (p : Tariff) (k : Fin 3) (q j : ℕ)
    (t : Timeline) (n : ℕ) (r : Ticket) (c : Change) (front : ℚ)
    (w : Weights k q L) (labels : L → Fin 11 → Option (Fin q))
    (x : p.History k t c) (N : Fin 11 → Miss)

def nameSet (v : Fin q → Donor.Tape45 (Event.width k)) (l : L) :=
  univ.filter fun y : (z : Fin 11) → Naming q t c z =>
    ∀ z, y z ∈ p.blockNames k t r v c (labels l) x z

def nameMass : ℚ :=
  ∑ v, ∑ l, ∑ _ ∈ p.nameSet k q t r c labels x v l, w v N l

def totalPower : ℚ := ∏ z, (p.blockPower k t r c x z : ℚ)

theorem power_pos : 0 < p.totalPower k t r c x := by
  apply prod_pos
  intro z _
  apply Nat.cast_pos.mpr
  unfold blockPower Rank.bitsFactor Rank.wordPower
  refine Nat.mul_pos (prod_pos fun _ _ => pow_pos (by decide) _)
    (Nat.mul_pos (prod_pos fun _ _ => pow_pos (by decide) _) ?_)
  split
  · exact prod_pos fun _ _ => pow_pos (by decide) _
  decide

theorem name_sum :
    (∑ v, ∑ l, w v N l * ∏ z, (p.blockReads k t r v c (labels l) x z : ℚ)) =
      p.nameMass k q t r c w labels x N * p.totalPower k t r c x := by
  unfold nameMass nameSet totalPower
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [block_factor,sum_const,nsmul_eq_mul,count_names,Nat.cast_prod,
    Nat.cast_mul,prod_mul_distrib]
  rw [mul_comm _ (w v N l),mul_assoc]

def nameBudget : Prop :=
  ∀ y, let M := p.historyMask k t (Event.path k r) c y
    p.shiftCost k q j t n (Event.path k r) c y = p.appliedCost k q j t n c M →
    p.nameMass k q t r c w labels y M ≤
      front * ((∏ z, p.readPrice k j t c z (M z)) * p.shiftFactor k q t n) /
        p.totalPower k t r c y

theorem allowance_of_names (h : p.nameBudget k q j t n r c front w labels) :
    p.allowance k q j t n r c front w labels := by
  apply allowance_of_reads
  intro y M hy
  rw [name_sum]
  exact (le_div_iff₀ (p.power_pos k t r c y)).mp (h y hy)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
