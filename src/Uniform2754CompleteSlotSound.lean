import Uniform2754CompleteMarkerRows
import Uniform2754CompleteSlotGridRaw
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

namespace MarkerExpr
open _root_.Uniform2754

theorem Encloses.visit {U s : ℕ} {P : MarkerRaw.Row} {x : MarkerExpr}
    (h : Encloses U P x) (hs : s+4 ≤ 36) (a : Fin 4) (k m : ℕ) :
    Encloses U (MarkerRaw.visitRow s a.val k m P) (.group (stampVisit s a k) m x) := by
  have e : MarkerRaw.visitRow s a.val k m P =
      MarkerRaw.groupRow (stampVisit s a k).date (stampVisit s a k).grade
        (lateMarks (stampVisit s a k) m) m P := by
    simp only [stampVisit,dif_pos hs,Visit.date,lateMarks,Visit.now,MarkerRaw.visitRow]
  rw [e]
  exact h.group_by _ _

theorem factor_eq (s : ℕ) (a : Fin 4) (k g : ℕ) (hg : 0 < g) :
    ticketFactor s a k g = (↑(min g (MarkerRaw.credit s a.val k)) : ℚ) / g := by
  change min 1 ((capacity s a k : ℚ)/g) = (↑(min g (capacity s a k)) : ℚ) / g
  rw [Nat.cast_min,←min_div_div_right (by positivity : (0:ℚ) ≤ g),div_self (by positivity)]

theorem packet_sound (U s : ℕ) (hu : 0 < U) (hs : s+4 ≤ 36) (a : Fin 4) (b l g : ℕ) :
    Encloses U (MarkerRaw.packetRow U s a.val b l g) (packet s a b l g) := by
  induction l generalizing g with
  | zero => exact encloses_unit hu
  | succ l ih =>
    rw [MarkerRaw.packetRow,packet]
    split
    · exact encloses_unit hu
    next ne =>
      have hg : 0 < g := Nat.pos_of_ne_zero ne
      have nd : (MarkerRaw.grades s a.val b).Nodup := List.nodup_range.filter _
      have eq : (MarkerRaw.grades s a.val b).toFinset = Ico b (Wide.Repair.cut s a) := by
        ext k
        simp [MarkerRaw.grades,MarkerRaw.cutoff,Wide.Repair.cut,and_comm]
      refine encloses_branch nd eq fun k _ => ?_
      rw [factor_eq s a k g hg]
      exact ((ih _).visit hs a k 1).scale_by hg

theorem ordered_sound (U s q : ℕ) (hu : 0 < U) (hs : s+4 ≤ 36) (a : Fin 4)
    (p : Policy) (fuel j r g : ℕ) :
    Encloses U (MarkerRaw.orderedRow U s a.val q p fuel j r g)
      (ordered s q a p fuel j r g) := by
  induction fuel generalizing j r g with
  | zero => exact encloses_zero U
  | succ fuel ih =>
    rw [MarkerRaw.orderedRow,ordered]
    by_cases yes : Hybrid.feasible q s a j g
    · rw [if_pos yes]
      have good : 0 < g → j < MarkerRaw.cutoff s a.val ∧ g ≤ q * MarkerRaw.credit s a.val j := yes
      rw [if_pos good,show MarkerRaw.stopAt p j r g = Hybrid.stop p j r g from rfl]
      cases Hybrid.stop p j r g with
      | some l => exact packet_sound U s hu hs a j l g
      | none =>
        have nd : (MarkerRaw.optionsAt r (MarkerRaw.credit s a.val j) g).Nodup :=
          List.nodup_range.filter _
        have eq : (MarkerRaw.optionsAt r (MarkerRaw.credit s a.val j) g).toFinset =
            (range (r+1)).filter (fun m => m=0 ∨ (m-1)*capacity s a j < g) := by
          ext m
          simp [MarkerRaw.optionsAt,MarkerRaw.credit,MarkerRaw.cutoff,capacity,Wide.Repair.cut]
        refine encloses_branch nd eq fun m _ => ?_
        exact (ih _ _ _).visit hs a j m
    have bad : ¬(0 < g → j < MarkerRaw.cutoff s a.val ∧ g ≤ q * MarkerRaw.credit s a.val j) := yes
    rw [if_neg yes,if_neg bad]
    exact encloses_zero U

theorem slot_sound (U s q : ℕ) (hu : 0 < U) (hs : s+4 ≤ 36) (a : Fin 4)
    (p : Policy) (r g : ℕ) :
    Encloses U (MarkerRaw.slotRow U s a.val q p r g) (singleSlot s q a p r g) := by
  rw [MarkerRaw.slotRow,singleSlot]
  refine Encloses.add ?_ (ordered_sound U s q hu hs a p _ 1 r g)
  by_cases h : 0 < g ∧ ¬(Hybrid.feasible q s a 1 g ∧ Hybrid.stop p 1 r g = some 0)
  · have direct : 0 < g ∧ ¬((0 < g → 1 < MarkerRaw.cutoff s a.val ∧
        g ≤ q * MarkerRaw.credit s a.val 1) ∧ MarkerRaw.stopAt p 1 r g = some 0) := h
    rw [if_pos direct,if_pos h]
    exact (encloses_unit hu).visit hs a 0 1
  have waive : ¬(0 < g ∧ ¬((0 < g → 1 < MarkerRaw.cutoff s a.val ∧
      g ≤ q * MarkerRaw.credit s a.val 1) ∧ MarkerRaw.stopAt p 1 r g = some 0)) := h
  rw [if_neg waive,if_neg h]
  exact encloses_zero U

#print axioms slot_sound

end MarkerExpr

namespace MarkerExpr
open _root_.Uniform2754

def asTest (E : MarkerRaw.Test) : MarkerTest := fun j l y => E j l y

def asPay (U : ℕ) (W : MarkerRaw.Rows) : SlotPay := fun a c => rowPay U (W a c)

theorem combine_eq (U : ℕ) (W : MarkerRaw.Rows) (m : Mask) (c : ℕ) (E : MarkerRaw.Test) :
    byCounts (asPay U W) m c (asTest E) =
      (MarkerRaw.combine W m c E : ℚ) / (U:ℚ)^m.length := by
  induction m generalizing c E with
  | nil => simp [byCounts,asTest,MarkerRaw.combine]
  | cons a m ih =>
    rw [byCounts,MarkerRaw.combine,List.length_cons,pow_succ']
    unfold asPay rowPay
    generalize W a c = P
    induction P with
    | nil => simp
    | cons t P ip =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_div,ip]
      congr 1
      simp only [termPay]
      have e : shiftCounts (asTest E) t.marks t.late t.returns = asTest (MarkerRaw.more E t) := rfl
      rw [e]
      change (t.weight : ℚ) / U * byCounts (asPay U W) m (c+t.marks) _ = _
      rw [ih,div_mul_div_comm,Nat.cast_mul]

theorem fixed_eq (U : ℕ) (hu : 0 < U) (W : MarkerRaw.Rows) (m : Mask)
    (hm : m ∈ masks) (c : ℕ) (σ : CarrierAccept.Shape) :
    byCounts (asPay U W) m c (requested σ) =
      (MarkerRaw.fixed U W m c σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2 : ℚ) / (U^4 : ℕ) := by
  have e : requested σ = asTest (MarkerRaw.wanted σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2) := by
    funext j l y
    simp [requested,asTest,MarkerRaw.wanted]
  have h : m.length ≤ 4 := (List.mem_sublists.mp (List.mem_toFinset.mp hm)).length_le
  rw [e,combine_eq,MarkerRaw.fixed,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hp : 0 < (U:ℚ) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel h]

#print axioms fixed_eq

end MarkerExpr

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
