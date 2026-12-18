import Uniform2754OrdinaryHistoryProbeMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


structure Factors where
  block : (i : Fin 11) → Site → Bits 4 → Fin (radix i.val) → ℚ
  last : Site → PhysicalRanks.Column → ℚ

namespace Factors
variable (F : Factors) (k : Fin 3)
def factorsAt (c : Core k) (u : Vector11) (z : PhysicalRanks.Column) :=
  (∏ i,F.block i ((routeOf k c).site (4*i.val)) (letter k i c) (u i)) *
    F.last ((routeOf k c).site 44) z
def amount (a : Ticket) :=
  factorsAt F k (draw k a).1 (draw k a).2.1 (draw k a).2.2.1
def meanBlock (i : Fin 11) (x : Site) (v : Bits 4) := avg (F.block i x v)
def finalSite (x : Site) := avg (F.last x)
def band (c : Core k) (i : Fin 11) :=
  F.meanBlock i ((routeOf k c).site (4*i.val)) (letter k i c)
def factorCore :=
  avg fun c : Core k => (∏ b,F.band k c b)*F.finalSite ((routeOf k c).site 44)
theorem factorMean : avg (F.amount k) = F.factorCore k := by
  rw [avgCongr (draw k),avgProd]
  apply congrArg avg
  funext c
  rw [avgProd]
  simp only [amount,Equiv.apply_symm_apply,factorsAt]
  simp_rw [avgProd (A:=PhysicalRanks.Column) (B:=Event.Other k)]
  simp_rw [avgConst,avgTimes]
  rw [←show avg (fun u : Vector11 => ∏ i,F.block i ((routeOf k c).site (4*i.val))
      (letter k i c) (u i)) = ∏ b,F.band k c b by
    unfold band meanBlock avg
    rw [prod_div_distrib,Fintype.prod_sum (fun b z =>
      F.block b ((routeOf k c).site (4*b.val)) (letter k b c) z)]
    simp only [Vector11,Fintype.card_pi,Nat.cast_prod]]
  conv => rhs;rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext u
  exact mul_comm _ _
theorem older (i : Fin 11) (c : Core k) (v : Bits 4) {a : Fin 11} (ha : a.val < i.val) :
    F.band k (redraw k i c v) a = F.band k c a := by
  unfold band
  rw [redrawPos _ _ _ _ _ (by omega)]
  have e : letter k a (redraw k i c v) = letter k a c := by
    funext d
    rw [←letterDir,←letterDir,redrawPast _ _ _ _ _ (by omega)]
  rw [e]

def via (i : Fin 11) (G : Site → ℚ) (x : Site) :=
  avg fun v : Bits 4 => F.meanBlock i x v * G (through x v 4)

#print axioms factorMean
end Factors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
