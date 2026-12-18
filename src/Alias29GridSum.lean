import Alias29NearGrid
import Alias29RareSize
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 70000
def nearRow (u q b : ℕ) (z : Count) (c : ℕ) :=
  Integer.total3 (fun a => debtAt u q b z a c) (colN (starts u b) q z c)
def nearTotal (u q b : ℕ) (z : Count) :=
  Integer.total3 (nearRow u q b z) (rowN (starts u b) q z)
theorem partialPay {n r m M : ℕ} (f : ℕ → ℚ) (v : ℕ → Integer.Triple)
    (hn : n ≤ 7) (hr : r ≤ 65) (hm : 7*m≤M) (hM : M<Integer.B)
    (h : ∀ i<n, Integer.Tallied (v i) m ∧ f i ≤ Integer.cost (v i) r)
    (hz : ∀ i<29, f i≠0 → i<n) :
    Integer.Tallied (Integer.total3 v n) M ∧
    (∑ i ∈ range 29, f i) ≤ Integer.cost (Integer.total3 v n) r := by
  have h1 := (Nat.mul_le_mul_right m hn).trans hm
  obtain ⟨t,e⟩ := Integer.tallySum v n m (h1.trans_lt hM) fun i hi => (h i hi).1
  refine ⟨t.weaken h1,?_⟩
  have eq : ∑ i ∈ range n, f i = ∑ i ∈ range 29, f i := by
    apply sum_subset (range_mono (by omega))
    intro i hi hu
    exact Classical.byContradiction fun he => hu (mem_range.mpr (hz i (mem_range.mp hi) he))
  rw [←eq,e r hr]
  exact sum_le_sum fun i hi => (h i (mem_range.mp hi)).2
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem nearBound (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : eligible b o.count) (r : ℕ) (hr : r≤65) :
    Integer.Tallied (nearTotal u Q b o.count) (2^470) ∧
    (∑ c ∈ range 29, ∑ a ∈ range 29, nearFee u Q b r o.count a c) ≤
      Integer.cost (nearTotal u Q b o.count) r := by
  apply partialPay (m:=2^467) _ _ (rowCap ..) hr (by decide +kernel) (by decide +kernel)
  · intro c hc
    have hc' : c<29 := (hc.trans_le (rowCap ..)).trans (by decide)
    apply partialPay (m:=2^464) _ _ (colCap ..) hr (by decide +kernel) (by decide +kernel)
    · exact fun a ha => nearCell o hu hb hq hs e r a c hr ha hc
    exact fun a ha hn => (nearSupport o hu hb hq r a c ha hc' hn).2
  intro c hc hn
  by_contra he
  apply hn
  apply sum_eq_zero
  intro a ha
  exact Classical.byContradiction fun ha' => he (nearSupport o hu hb hq r a c (mem_range.mp ha) hc ha').1
#print axioms nearBound
end
end Short2755.Primary.RootGame.Alias29.Reentry
