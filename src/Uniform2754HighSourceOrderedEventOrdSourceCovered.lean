import Uniform2754HighSourceOrderedEventOrdSourceClosure
import Uniform2754HighSourceOrderedEventOrdSourceProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def Admissible (a : Code.Site) : Prop :=
  2 ≤ a.G ∧ a.G ≤ 7 ∧ a.age < a.G ∧ 2^a.G ≤ a.tc ∧ a.tc < 2^a.G+2^a.G ∧
  1024 ≤ a.x ∧ a.x ≤ 1024 + 2^a.age

def covered (a : Code.Site) (g v q depth : ℕ) : ℚ :=
  if g < a.age+10 then
    min 1 (siblingCost a.age g v a.x (charge (4*(q:ℚ)/2048) depth))
  else 0

theorem covered_product {charges : ℕ} (plans : Code.Plans charges)
    (ha : Code.Plans.Audited plans) {g q j : ℕ} (hj : j < 26)
    (hc : chargeTest q (Code.field charges 96 j))
    (sites : ℕ → Code.Site) (v : ℕ → ℕ) (depth m : ℕ)
    (hs : ∀ i < m, Admissible (sites i))
    (hv : ∀ i < m, Compatible (sites i).tc (sites i).G g (v i)) :
    (Code.Plans.unpaid plans sites g j m : ℚ)/2^48 ≤
      ∏ i ∈ range m, (1-covered (sites i) g (v i) q depth) := by
  apply unpaid_bound
  intro i hi
  obtain ⟨hl,hu,he,ht,ht',hx,hx'⟩ := hs i hi
  unfold covered Code.Plans.rowPrice
  split
  · rename_i hg
    refine ⟨min_le_left _ _,?_⟩
    have h := audited_bound plans ha hl hu he ht ht'
      (show (sites i).x-1024 ≤ 2^(sites i).age by omega) hg (hv i hi) hj hc depth
    rw [Nat.add_sub_of_le hx] at h
    exact h
  simp

#print axioms covered_product
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
