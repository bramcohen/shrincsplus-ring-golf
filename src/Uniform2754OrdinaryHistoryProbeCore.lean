import Uniform2754OrdinaryHistoryProbeWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (r : Ticket) (D : Finset Atom)

def clearEnd (x : Site) :=
  avg fun z : PhysicalRanks.Column => Masks.ind (endSafe k r D (PhysicalRanks.realize x z))

def corePrice :=
  avg fun c : Core k =>
    (∏ b,clearRate k r D (routeOf k c) b)*clearEnd k r D ((routeOf k c).site 44)

theorem onTicket (a : Ticket) :
    clearPath k r D (routeOf k (draw k a).1) (draw k a).2.1 ↔
    ∀ t<44,safeTurn k r D t ((Event.path k a).site t) (Event.turn a t) (Event.digits a t) := by
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [drawSite _ _ _ ht.le,sameDir _ _ _ ht]
  rfl

def packedMask (v : Core k × Vector11 × PhysicalRanks.Column × Event.Other k) : ℚ :=
  Masks.ind (clearPath k r D (routeOf k v.1) v.2.1) *
    Masks.ind (endSafe k r D (PhysicalRanks.realize ((routeOf k v.1).site 44) v.2.2.1))

theorem packedMean : avg (packedMask k r D) = corePrice k r D := by
  rw [avgProd]
  apply congrArg avg
  funext c
  rw [avgProd,←clearProduct]

  have single (u : Vector11) :
      avg (fun x => packedMask k r D (c,u,x)) =
      Masks.ind (clearPath k r D (routeOf k c) u) * clearEnd k r D ((routeOf k c).site 44) := by
    rw [avgProd]
    unfold packedMask
    dsimp only
    simp_rw [avgConst]
    rw [avgTimes]
    rfl
  simp_rw [single]
  conv => rhs;rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext u
  exact mul_comm _ _

theorem avoidProduct (j : ℕ) (b : Bool) (T : Finset Probe)
    (hj : j<44) (need : ∀ q ∈ T,selected j b q) :
    singleAvoid k j r b T = corePrice k r (batchAtoms k j r b T) := by
  rw [←packedMean,avgCongr (draw k).symm]
  apply congrArg avg
  funext a
  rw [packedMask,Equiv.symm_symm,sameEnd,onTicket,batchIff,rowIff _ _ _ _ _ (validBatch k j r b T hj need)]
  simp only [Masks.ind]
  split_ifs <;> simp_all

#print axioms avoidProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
