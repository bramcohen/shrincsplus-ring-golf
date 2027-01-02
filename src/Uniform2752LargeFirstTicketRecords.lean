import Uniform2752LargeFirstFixedPool
import Uniform2752LargeFirstTicketMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem sum_records {V M I : Type} [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M]
    (D : Finset I) (v : I → V) (mask : I → M) (weight : I → ℚ) (N : V → M → ℚ) :
    (∑ w, ∑ m, (∑ i ∈ D with v i = w ∧ mask i = m, weight i) * N w m) =
      ∑ i ∈ D, weight i * N (v i) (mask i) := by
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  simp_rw [sum_comm (s := (univ : Finset M)) (t := D)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (v i)]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

structure Records (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (r : Ticket) (c : Change) (front : ℚ) where
  I : Type
  D : Finset I
  v : I → Fin q → Tape45 (Event.width k)
  labels : I → Fin 11 → Option (Fin q)
  M : I → Fin 11 → Miss
  weight : I → ℚ
  weight0 : ∀ i ∈ D, 0 ≤ weight i
  counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t
  fits : ∀ i ∈ D, ∀ z, let C := Refresh.sameSite (bundle45 k (v i)) (Event.path k r) z
    (∀ l, labels i z = some l → l ∈ freshSet C) ∧
    (labels i z).map (turn C) = compulsory c z ∧
    ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support
  budget : ∀ x, let N := p.historyMask k t (Event.path k r) c x
    p.shiftCost k q j t n (Event.path k r) c x = p.appliedCost k q j t n c N →
    (∑ i ∈ D with N = M i, weight i * (p.copies k t r (v i) c (labels i) x : ℚ)) ≤
      (Fintype.card (Moves t c) : ℚ) * front *
        ((∏ z, p.directionFee k j t c z (N z)) * p.shiftFactor k q t n)

namespace Records
variable {p : Tariff} {k : Fin 3} {q j : ℕ} {t : Timeline} {n : ℕ}
  {r : Ticket} {c : Change} {front : ℚ}

def grouped (R : Records p k q j t n r c front)
    (v : Fin q → Tape45 (Event.width k)) (M : Fin 11 → Miss) :=
  ∑ i ∈ R.D with R.v i = v ∧ R.M i = M, R.weight i

theorem bound (R : Records p k q j t n r c front) (front0 : 0 ≤ front) :
    ticketMass k q r R.grouped / Fintype.card (Pool (Option (Fin q)) Ranks) ≤
      front * ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  letI : Nonempty (Pool (Option (Fin q)) Ranks) :=
    ⟨fun _ z => ⟨0,(Paths.limits z.val).1⟩⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos :
    0 < (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ))).mpr
  unfold ticketMass grouped
  rw [sum_records R.D R.v R.M R.weight
    (fun v M => ∑ u : Pool (Option (Fin q)) Ranks
      with tapeMask (bundle45 k v) (Event.path k r) u = M, (1 : ℚ)),mul_comm _ (Fintype.card _ : ℚ)]
  exact p.fixed_pool k j t r n c R.D R.v R.labels front front0 R.M R.weight
    R.weight0 R.counts R.fits R.budget

end Records
#print axioms sum_records
#print axioms Records.bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
