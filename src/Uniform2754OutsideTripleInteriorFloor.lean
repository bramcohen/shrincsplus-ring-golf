import Uniform2754OutsideTripleResidualScreen
import Uniform2754OutsideTripleHistoricalGuard
import Uniform2754OutsideTripleOverlapDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev EndCode := Site × Bool × Bool × Fin 255

def endCode (k : Fin 3) (r : Ticket) : EndCode :=
  ((Event.path k r).site 44,Event.turn r 44,Event.turn r 45,(splitRanks r.2).2)

theorem endCodeGuard {k : Fin 3} {q : ℕ} {a : Bucket (q+1)} {r : Ticket}
    (e : endCode k r = endCode k (a 0)) : guardEvent k (q+1) a r := by
  have ge : Event.terminal k r = Event.terminal k (a 0) := by
    simp only [endCode,Prod.mk.injEq] at e
    change End.mk ((Event.path k r).site 44) (Event.turn r 44) (Event.turn r 45) (Event.last r) =
      End.mk ((Event.path k (a 0)).site 44) (Event.turn (a 0) 44) (Event.turn (a 0) 45) (Event.last (a 0))
    unfold Event.last
    rw [e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold guardEvent
  rw [ge]
  exact ⟨⟨0,Or.inr ⟨rfl,le_rfl⟩⟩,⟨0,Or.inl ⟨rfl,le_rfl⟩⟩,Or.inl ⟨0,Or.inr ⟨rfl,le_rfl⟩⟩⟩

theorem guardFloor (k : Fin 3) (q : ℕ) :
    Load.unitCap k ≤ (2049*4*255:ℚ) * occurrenceCost guardEvent k (q+1) := by
  have h := screenFloor (endCode k) guardEvent k q (fun _ _ e => endCodeGuard e)
  rw [show (Fintype.card EndCode : ℚ) = 2049*4*255 by
    simp only [EndCode,Fintype.card_prod,Fintype.card_bool,Site,Fintype.card_fin];norm_num] at h
  exact h

def headGuard : Occurrence := fun k n a r => guardEvent k n a r ∧
  ∃ i,∀ j<6, (Event.path k (a i)).site j = (Event.path k r).site j ∧ DirectBy k j r (a i)

abbrev HeadCode := Site × (Fin 6 → Bool) × (Fin 2 → Fin 2025) × EndCode

def headCode (k : Fin 3) (r : Ticket) : HeadCode :=
  ((Event.path k r).site 0,fun j => Event.turn r j.val,
   fun b => ⟨((splitRanks r.2).1 ⟨b.val,by omega⟩).val, by
     have e := ((splitRanks r.2).1 ⟨b.val,by omega⟩).isLt
     exact e.trans_le (by unfold radix; split_ifs <;> decide)⟩,endCode k r)

theorem prefixFloor (k : Fin 3) (q : ℕ) :
    Load.unitCap k ≤ (2049*2^6*2025^2*(2049*4*255):ℚ) * occurrenceCost headGuard k (q+1) := by
  rw [←show (Fintype.card HeadCode : ℚ) = 2049*2^6*2025^2*(2049*4*255) by
    simp only [HeadCode,EndCode,Fintype.card_prod,Fintype.card_bool,Site,Fintype.card_fin,Fintype.card_fun]
    norm_num]
  apply screenFloor (headCode k)
  intro a r e
  refine ⟨endCodeGuard (congrArg (fun z : HeadCode => z.2.2.2) e),0,?_⟩
  have turn (j : ℕ) (hj : j<6) : Event.turn r j = Event.turn (a 0) j :=
    congrFun (congrArg (fun z : HeadCode => z.2.1) e) ⟨j,hj⟩
  have site (j : ℕ) (hj : j<6) :
      (Event.path k r).site j = (Event.path k (a 0)).site j := by
    induction j with
    | zero => exact congrArg Prod.fst e
    | succ j ih =>
      rw [(Event.path k r).follows,(Event.path k (a 0)).follows,ih (by omega)]
      exact congrArg _ (turn j (by omega))
  intro j hj
  have eq : Event.digits r j = Event.digits (a 0) j := by
    let b : Fin 11 := ⟨j/4,by omega⟩
    have d : (splitRanks r.2).1 b = (splitRanks (a 0).2).1 b := by
      apply Fin.ext
      have v := congrArg Fin.val (congrFun (congrArg (fun z : HeadCode => z.2.2.1) e) ⟨j/4,by omega⟩)
      exact v
    unfold Event.digits
    rw [ordinaryAt _ j b rfl,ordinaryAt _ j b rfl,d]
  refine ⟨(site j hj).symm,Or.inr ⟨?_,eq.le⟩⟩
  change Alias29.step ((Event.path k (a 0)).site j) (!(Event.turn (a 0) j)) =
    Alias29.step ((Event.path k r).site j) (!(Event.turn r j))
  rw [site j hj,turn j hj]

theorem prefixTooLarge :
    10^13 ≤ Load.commonPrice 0 9 * occurrenceCost headGuard 0 10 := by
  have h : (10^13 : ℚ) * (2049*2^6*2025^2*(2049*4*255)) ≤
      Load.commonPrice 0 9 * Load.unitCap 0 := by decide +kernel
  have p : 0 ≤ Load.commonPrice 0 9 := by unfold Load.commonPrice Load.common; positivity
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2049*2^6*2025^2*(2049*4*255))
  exact h.trans ((mul_le_mul_of_nonneg_left (prefixFloor 0 9) p).trans_eq (by ring))

#print axioms guardFloor
#print axioms prefixTooLarge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
