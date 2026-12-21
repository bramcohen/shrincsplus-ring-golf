import Uniform2754ChainLateProofTraceDiscount

/-! A separate daily price for each realized mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}

local instance fiberDecidable : DecidableEq (ℕ → Finset (Fin n)) := Classical.typeDecidableEq _

def maskSet (k : Fin 3) (p : Profile) (x : Ticket) (y : Bucket n) (z : Trace n j) :=
  (positiveLabels k p x y z).image Prod.fst

def witnesses (k : Fin 3) (p : Profile) (x : Ticket) (y : Bucket n) (z : Trace n j)
    (A : ℕ → Finset (Fin n)) (u : Ranks (Fin n)) (a : Schedule n j) :=
  let v := rerank k x u.2
  let b := rerankBucket k y u
  (∃ s, realizes k v b p z s) ∧ admissibleStops k v b a (finish z) ∧
    encode k v b a = z ∧ eligibility k v b a = A

theorem mask_witness {e : Item n} (he : e ∈ positiveLabels k p x y z) :
    ∃ u a, witnesses k p x y z e.1 u a ∧ charge k p x y z u = e.2 := by
  obtain ⟨m,pos⟩ := mem_filter.mp he
  unfold labels at m
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  have ok : ∃ s, realizes k (rerank k x u.2) (rerankBucket k y u) p z s := by
    by_contra no
    simp only [label,dif_neg no] at pos
    exact lt_irrefl _ pos
  have h := ok.choose_spec.2.2
  refine ⟨u,h.choose,⟨ok,h.choose_spec.1,h.choose_spec.2,?_⟩,?_⟩ <;> simp only [label,dif_pos ok]

theorem fiber_le (hn : 0 < n) (hj : j < 44) (C : (ℕ → Finset (Fin n)) → ℚ)
    (cover : ∀ A u a, witnesses k p x y z A u a →
      affordable k (rerank k x u.2) (rerankBucket k y u) j (finish z) (C A)) :
    cost k p x y z ≤ ∑ A ∈ maskSet k p x y z, C A * rankPrice j A := by
  unfold maskSet
  rw [sum_image (unique_mask hn hj)]
  unfold positiveLabels cost
  rw [sum_filter]
  apply sum_le_sum
  intro e he
  have nn : 0 ≤ rankPrice j e.1 := by
    rw [rankPrice,←checksPrice e.1 hj]
    exact probNN _
  split
  next pos =>
    obtain ⟨u,a,h,eq⟩ := mask_witness (mem_filter.mpr ⟨he,pos⟩)
    apply mul_le_mul_of_nonneg_right _ nn
    rw [←eq,charge,terminalCharge,dif_pos h.1]
    exact peak_le hn h.1.choose_spec.1 (cover _ _ _ h)
  next off => exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt off) nn

#print axioms mask_witness
#print axioms fiber_le
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
