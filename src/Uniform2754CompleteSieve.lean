import Uniform2754CompleteRawBridge
import Uniform2754CompleteRankEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

open _root_.Uniform2754.RankRaw (addBit sieve)
open RawBridge

theorem push_eq : ∀ (m : Fin 16) (a : Fin 4),
    subset (addBit m a).val = insert a (subset m.val) := by decide +kernel

def selectedMasks (l : List (Fin 4)) (m : Fin 16) :=
  (above (subset m.val)).filter fun v => ∀ a ∈ l, a ∈ v.toFinset → a ∈ subset m.val

theorem select_keep (a : Fin 4) (l : List (Fin 4)) (m : Fin 16) (ha : _root_.Uniform2754.RankRaw.bitAt m a = 1) :
    selectedMasks (a::l) m = selectedMasks l m := by
  have mem : a ∈ subset m.val := mem_filter.mpr ⟨mem_univ _,ha⟩
  ext v
  simp [selectedMasks,mem]

theorem select_split (a : Fin 4) (l : List (Fin 4)) (m : Fin 16) (ha : _root_.Uniform2754.RankRaw.bitAt m a ≠ 1)
    (fresh : a ∉ l) :
    selectedMasks (a::l) m = (selectedMasks l m).filter (fun v => a ∉ v.toFinset) ∧
    selectedMasks l (addBit m a) = (selectedMasks l m).filter (fun v => a ∈ v.toFinset) := by
  have no : a ∉ subset m.val := fun h => ha (mem_filter.mp h).2
  constructor
  · ext v
    simp [selectedMasks,no,and_left_comm,and_comm]
  ext v
  simp only [selectedMasks,above,mem_filter,push_eq,insert_subset_iff,mem_insert]
  have eq : (∀ b ∈ l, b ∈ v.toFinset → b = a ∨ b ∈ subset m.val) ↔
      (∀ b ∈ l, b ∈ v.toFinset → b ∈ subset m.val) := by
    constructor
    · intro h b hb hv
      exact (h b hb hv).resolve_left (fun e => fresh (e ▸ hb))
    exact fun h b hb hv => Or.inr (h b hb hv)
  rw [eq]
  tauto

#print axioms select_split

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
