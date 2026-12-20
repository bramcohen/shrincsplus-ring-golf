import Uniform2754HighSourceOrderedEventOrdPinSoloEdge
import Uniform2754HighSourceOrderedEventOrdPinRaw

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

local notation "chainD" => ForestMoment.extend (ForestMoment.base h path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

theorem chain_mass_prod (d : ForestMoment.Chain) (f : ℕ → Slice) (n s : ℕ) :
    d.mass f n s (f s) = ∏ j ∈ range n, d.edge (s+1+j) (f (s+j)) (f (s+1+j)) := by
  induction n generalizing s with
  | zero => simp [ForestMoment.Chain.mass]
  | succ n ih =>
    rw [ForestMoment.Chain.mass,ih,prod_range_succ',mul_comm]
    simp only [Nat.add_zero,Nat.add_left_comm,Nat.add_comm]

include hp in
theorem empty_bundle_le {N : ℕ} {Y : Family N} (hy : Y ∈ middle R N 36) :
    (∏ p ∈ pinsOf 0 Y, PinFlow.marked B (pinsOf 0 Y) p.1 p.2) *
      (∏ p ∈ pinsOf 0 Y, rawSolo R e p) ≤ (chainD).mass (readDay Y) 36 9 ∅ := by
  obtain ⟨hl,ht⟩ := mem_filter.mp hy
  obtain ⟨hm,hq⟩ := mem_filter.mp hl
  have hr := (mem_filter.mp hm).2.2
  have h9 : readDay Y 9 = ∅ := by
    unfold readDay
    split
    · exact hq _ (by simp)
    · rfl
  rw [mul_comm,← prod_mul_distrib,← h9,chain_mass_prod]
  change (∏ p ∈ pinsOf 0 Y, solo R B (pinsOf 0 Y) e p) ≤ _
  rw [prod_pins hq ht]
  apply prod_le_prod
  · intro j hj
    have hj' := mem_range.mp hj
    exact prod_nonneg fun x _ => mul_nonneg (rawSolo_cap h path hp (t:=10+j)
      (by omega) (by omega) x).1 (marked_nonneg (fun t => le_max_right _ _))
  · intro j hj
    have hj' := mem_range.mp hj
    exact solo_edge h path hp Y hr (t:=10+j) (by omega) (by omega) _

#print axioms empty_bundle_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
