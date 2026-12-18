import Uniform2754ChainOrderedProofNativeInvoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource

theorem independent (p : Fin 44) (lo : 32 ≤ p.val) (k : Fin 3) :
    form k p.val = form 0 p.val := by
  have q (w : Fin 3) : degreeScale w.val (p.val+1)=1 :=
    scaleLate w ⟨p.val+1,by omega⟩ (by simp;omega)
  funext r d s m
  unfold form
  rw [q k,q 0]

theorem sharedCeiling (p : Fin 44) (lo : 32 ≤ p.val) (k : Fin 3) (s m : ℕ)
    (tag : Paired.Status → Group) :
    ceilingRates k p.val s m tag = ceilingRates 0 p.val s m tag := by
  have q : menuRate k p.val s m = menuRate 0 p.val s m := by
    funext a
    unfold menuRate
    rw [independent p lo k]
  funext r
  simp only [ceilingRates,peak,q]

theorem sharedBill (p : Fin 44) (lo : 32 ≤ p.val) (k : Fin 3) (n : ℕ)
    (tag : Paired.Status → Group) :
    totalBill k p tag (n:=n) = totalBill 0 p tag := by
  funext g
  simp only [totalBill,lastBill,quotation,amount,sharedCeiling p lo k]
#print axioms sharedBill
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
