import Uniform2754IncompleteWaveEndGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}
variable {bs : List Bool} {z : EndRow i.own}

def Drawn (i : Itinerary n) (k : Fin 3) (bs : List Bool) (z : EndRow i.own) (e : Shape n) :=
  ∃ r b a, i.Closed k r b a ∧ a.e = e ∧ readBits r 36 8 = bs ∧
    z none = GuardTile.digit r.2 ∧ ∀ j : i.own, z (some j) = GuardTile.digit (b j.val).2

theorem turnsEq (R : Roots) {e : Shape n} (len : e.1.length = 10) :
    turnCharge (rates R 0 0 0) ∅ i.endSet e = (1 / 2^8 : ℚ) * (bits e i.endSet / 4) := by
  simp only [turnCharge,len,sdiff_empty,prod_empty,mul_one,unitFee,Bool.false_eq_true,
    if_false,rates,if_true,_root_.Uniform2754.IncompleteRows.price,Nat.zero_sub,pow_zero,
    NNRat.cast_one,bits]
  ring

theorem sumDraw (R : Roots) (bs : List Bool) (v : EndRow i.endSet)
    (g : i.ledger.GuardOK 36 i.endSet) (A : Finset (Shape n))
    (h : ∀ e ∈ A, i.inDraw (rates R 0 0 0) bs v e) :
    let p := rates R 0 0 0
    ∑ e ∈ A, turnCharge p ∅ i.endSet e ≤
      (1 / 2^8 : ℚ) * (i.ledger.staticFee p 36 ∅ * i.ledger.draw p 36 bs i.endSet ∅ v) := by
  intro p
  rw [Ledger.draw,drawTotal,mul_sum,mul_sum]
  apply chargeCover A _ _ _ (fun e d => ∃ T ∈ i.ledger.survivors.powersetCard d,
    i.ledger.inGroup p 36 bs i.endSet ∅ T (i.ledger.freshSet 36 i.endSet) v e)
    (fun _ _ => Ledger.turnNN ..) h
  intro d _ D _ hd
  rw [mul_sum,mul_sum]
  apply chargeCover D _ _ _ (fun e T => i.ledger.inGroup p 36 bs i.endSet ∅ T
    (i.ledger.freshSet 36 i.endSet) v e) (fun _ _ => Ledger.turnNN ..) hd
  intro T ht C _ hc
  exact Ledger.groupLe (by decide) (empty_subset _) g (mem_powersetCard.mp ht).1 C hc

theorem endDrawLe (R : Roots) (small : n ≤ 28) (m : i.matched k B r b)
    (A : Finset (Shape n)) (h : ∀ e ∈ A, i.Drawn k bs z e) :
    ∑ e ∈ A, bits e i.endSet / 4 ≤ i.endDraw R bs z := by
  obtain ⟨a,u⟩ := closed m
  have g := u.guard small
  have sub := endSub m
  let v := restrictGuard sub z
  have t (e) (he : e ∈ A) : e.1.length = 10 ∧ i.inDraw (rates R 0 0 0) bs v e := by
    obtain ⟨r',b',c,w,rfl,rfl,zt,zh⟩ := h e he
    refine ⟨?_,w.inDraw small _ v zt (fun j => zh ⟨j.val,sub j.property⟩)⟩
    rw [w.fin.ending.bits]
    exact (readBitsOk ..).1
  have d := sumDraw R bs v g A (fun e he => (t e he).2)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℚ) < 1 / 2^8)
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun e he => (turnsEq (i:=i) R (t e he).1).symm)) ?_
  simp only [Ledger.draw,inter_empty,v,restrictDraw sub g.inc] at d
  exact d

#print axioms endDrawLe
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
