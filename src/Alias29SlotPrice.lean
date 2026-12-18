import Alias29MixEdge
import Alias29LaneBound
import Alias29FineLimit
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def slotPrice (u q b s r a c : ℕ) (z : Count) (i : ℕ) :=
  if z.k+a+c≥7 ∨ z.k=0 then flatTerm b s q z.k a c z (price u q (b+1)) i
  else piece b s q r z.k a c z (action q b z) (price u q (b+1)) i
theorem slotBill {u q b s r a c i p : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : eligible b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11)
    (hi : i≤z.k+a+c) (hr : r≤65)
    (hp : p*Integer.scalar (Integer.shape b) s z.k a c i ≤ 2^216) :
    let y := Integer.edge b (Integer.shape b) s z.k a c i p (slotWord u q b z (z.k+a+c) i)
    Integer.Tallied y (2^460) ∧ dyad p*slotPrice u q b s r a c z i ≤ Integer.cost y r := by
  have base := slotBound hs hq hj h e ht hl hi (v:=0) (Or.inl rfl)
  have nn : 0 ≤ dyad p := by unfold dyad; positivity
  by_cases flat : z.k+a+c≥7 ∨ z.k=0 ∨ i=0
  · have eq : slotPrice u q b s r a c z i = flatTerm b s q z.k a c z (price u q (b+1)) i := by
      unfold slotPrice
      split
      · rfl
      · have : i=0 := by omega
        subst i
        exact zeroPiece _ hlaw hb (by omega) (by omega)
    obtain ⟨t,m⟩ := Integer.flatEdge (j:=b) (f:=slotWord u q b z (z.k+a+c) i) base.size flat hp r
    rw [eq,flatTerm]
    exact ⟨t,le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (base.limit 0 (by decide)) (Nat.cast_nonneg _)) nn) m⟩
  have hn : i≠0 := by omega
  have hz : action q b z (z.k+a+c) i=true ↔ 8≤b ∧ i<z.k+a+c := by
    rw [action,decide_eq_true_eq];omega
  have alt (u1 : action q b z (z.k+a+c) i=true) := slotBound hs hq hj h e ht hl hi
    (v:=1) (Or.inr ⟨rfl,hz.mp u1⟩)
  obtain ⟨t,m⟩ := mixEdge (f:=slotWord u q b z (z.k+a+c) i)
    hlaw hb (show z.k≠0 by omega) (by omega) hi hn hj hr hz base.size
    (fun u1 => (alt u1).size) (fun u1 => (alt u1).same) hp
  refine ⟨t,le_trans (mul_le_mul_of_nonneg_left ?_ nn) m⟩
  have other : SlotBound u q b z (z.k+a+c) i (if action q b z (z.k+a+c) i then 1 else 0) := by
    split
    · exact alt (by assumption)
    · exact base
  simp only [slotPrice,if_neg (show ¬(z.k+a+c≥7 ∨ z.k=0) by omega),piece,Integer.rowValue,
    sum_add_distrib,←sum_div]
  have e1 := weightedLimitRow base (bins b s 0 z.k a c i) r 0 hn
  have e2 := weightedLimitRow other (gain b s z.k a c i) r 1 hn
  rw [show z.k+a+c-z.k=a+c by omega,Nat.sub_zero] at e1
  rw [show z.k+a+c-z.k=a+c by omega] at e2
  exact add_le_add (add_le_add e1 (div_le_div_of_nonneg_right e2 (by split <;> norm_num)))
    (mul_le_mul_of_nonneg_left (base.limit 0 (by decide)) (Nat.cast_nonneg _))
#print axioms slotBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
