import Uniform2754ChainLateProofDpPooledCore
import Uniform2754ChainLateProofDpTariff

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset
noncomputable section

structure SharedCharge where
  date : Fin 44
  width : Fin 3
  load : Fin 28
  ticks : ℕ
  paid : censusCharge date width load ≤ ticks

abbrev SharedCharges := Component (Option SharedCharge)

def sharedMatches (rows : SharedCharges) (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  match rows j k i with
  | none => false
  | some r => decide (r.date = j ∧ r.width = k ∧ r.load = i)

def SharedComplete (rows : SharedCharges) : Prop :=
  ∀ (j : Fin 44) (k : Fin 3) (i : Fin 28),
    32 ≤ j.val → 3 ≤ i.val+1 → j.val < 40 →
      (if j.val ≤ 34 then 10 else if j.val = 35 then 9 else 11) ≤ i.val+1 →
      sharedMatches rows j k i = true

instance (rows : SharedCharges) : Decidable (SharedComplete rows) := by
  unfold SharedComplete
  infer_instance

def sharedTicks (rows : SharedCharges) (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ((rows j k i).map SharedCharge.ticks).getD 0

def sharedTotal (rows : SharedCharges) :=
  ∑ k, ∑ i, ∑ j : Fin 44, if 32 ≤ j.val then sharedTicks rows j k i else 0

theorem sharedProjection (rows : SharedCharges) (complete : SharedComplete rows) :
    pooled projected ≤ (sharedTotal rows : ℚ) := by
  apply pooled_projection (B := ⟨fun _ _ _ => 0,sharedTicks rows,fun _ _ _ => 0⟩)
  apply projFits_of_tariff
  intro j k i row np
  have ok := complete j k i row.1 row.2 np.1 np.2
  change censusCharge j k i ≤ (sharedTicks rows j k i : ℚ)
  unfold sharedMatches at ok
  cases he : rows j k i with
  | none => simp [he] at ok
  | some r =>
    rw [he] at ok
    have keys : r.date = j ∧ r.width = k ∧ r.load = i := of_decide_eq_true ok
    obtain ⟨rfl,rfl,rfl⟩ := keys
    rw [sharedTicks,he]
    exact r.paid

#print axioms sharedProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
