import Uniform2754ChainLateProofTraceRanked
import Uniform2754ChainLateProofGeometry

/-! The charge at a fixed trace does not vary between successful rank
draws. Thus a repeated eligibility mask can be charged only once. -/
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

theorem paid_label (hj : j < 44) {e : Item n} (he : e ∈ labels k p x y z) (pos : 0 < e.2) :
    ∃ s, peakSet k x y j (finish z) s ∧ netCharge k x y j (finish z) s = e.2 := by
  unfold labels at he
  obtain ⟨u,_,rfl⟩ := mem_image.mp he
  let v := rerank k x u.2
  let b := rerankBucket k y u
  have ok : ∃ s, realizes k v b p z s := by
    by_contra no
    simp only [label] at pos
    rw [dif_neg no] at pos
    exact lt_irrefl _ pos
  obtain ⟨a,plan,_⟩ := ok.choose_spec.2.2
  have swap (i : Fin n) :
      rawFactor k v (b i) j (finish z i) = rawFactor k x (y i) j (finish z i) :=
    swapFactor k x (y i) u.2 (fun c => u.1 c i) _ hj (plan.2.2 i).2.1
  refine ⟨ok.choose,?_,?_⟩
  · have peak := ok.choose_spec.1
    simp only [peakSet,swap] at peak
    exact peak
  · have eq : (label k p x y z u).2 = netCharge k v b j (finish z) ok.choose := by
      simp only [label]
      rw [dif_pos ok]
      change terminalCharge k v b p z = _
      rw [terminalCharge,dif_pos ok]
    rw [eq]
    simp only [netCharge,swap]

theorem label_le (hn : 0 < n) (hj : j < 44) {e : Item n} (he : e ∈ labels k p x y z)
    (pos : 0 < e.2) {c : ℚ} (pay : affordable k x y j (finish z) c) : e.2 ≤ c := by
  obtain ⟨s,peak,eq⟩ := paid_label hj he pos
  exact eq ▸ peak_le hn peak pay

def positiveLabels (k : Fin 3) (p : Profile) (x : Ticket) (y : Bucket n) (z : Trace n j) :=
  (labels k p x y z).filter fun e => 0 < e.2

theorem unique_mask (hn : 0 < n) (hj : j < 44) :
    Set.InjOn (fun e : Item n => e.1) (↑(positiveLabels k p x y z)) := by
  have le (e f : Item n) (he : e ∈ positiveLabels k p x y z)
      (hf : f ∈ positiveLabels k p x y z) : e.2 ≤ f.2 := by
    obtain ⟨m,pos⟩ := mem_filter.mp he
    obtain ⟨l,good⟩ := mem_filter.mp hf
    obtain ⟨s,peak,eq⟩ := paid_label hj l good
    exact label_le hn hj m pos ⟨s,peak.1,peak.2.1,eq.le⟩
  intro e he f hf same
  exact Prod.ext same (le_antisymm (le e f he hf) (le f e hf he))


local instance masksDecidable : DecidableEq (ℕ → Finset (Fin n)) := Classical.typeDecidableEq _

theorem cost_le (hn : 0 < n) (hj : j < 44) {c : ℚ}
    (pay : affordable k x y j (finish z) c) :
    cost k p x y z ≤ c * ∑ A ∈ (positiveLabels k p x y z).image Prod.fst, rankPrice j A := by
  rw [sum_image (unique_mask hn hj),mul_sum]
  unfold positiveLabels cost
  rw [sum_filter]
  apply sum_le_sum
  intro e he
  have nn : 0 ≤ rankPrice j e.1 := by
    rw [rankPrice,←checksPrice e.1 hj]
    exact probNN _
  split
  next pos => exact mul_le_mul_of_nonneg_right (label_le hn hj he pos pay) nn
  next nonpos => exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nonpos) nn

#print axioms cost_le
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
