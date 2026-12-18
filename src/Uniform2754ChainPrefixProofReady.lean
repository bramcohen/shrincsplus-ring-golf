import Uniform2754ChainPrefixProofFused
import Uniform2754ChainOrderedProofNativeReady
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending



open Mixed.Ending.Invoice (Cert)



open Mixed.Kernel
def readySheet (p : Fin 44) (b : Fin 11) (c u n : ℕ) :=
  lastSheet u n b c (fun w => Ending.Invoice.ready n p n w)
    (fun _ r => Ending.Invoice.readyPool n p n r) (Ending.sliced c)

def readyTotal (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (readySheet p b c u n):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem fullReady {i : Fin 28} (eq : 4*b.val+c=p.val) (hc : c<4)
    (bits : ℕ) (C : Switches) (hb : 8 ≤ b.val) (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      readyTotal p b c (Event.width k) (i.val+1) bits C) := by
  have hn : i.val+1 ≤ 28 := by omega
  have hd : 0 < Ending.Invoice.denominator (i.val+1) := by unfold Ending.Invoice.denominator;positivity
  have hu := widthOK k
  have pos : 0 < Mixed.Packed.scale (Event.width k) b.val (i.val+1)
      (Ending.Invoice.denominator (i.val+1)) := by
    have h := (limits b.val).1
    have hd' := Mixed.Packed.denPos hu b.val
    unfold Mixed.Packed.scale Mixed.denominator
    positivity
  let J := fun w => Ending.Invoice.ready (i.val+1) p (i.val+1) w
  let F := fun (_ : ℕ) r => Ending.Invoice.readyPool (i.val+1) p (i.val+1) r
  rw [readyTotal,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a),
    readySheet,terminalEq,←Ending.slicedEq b c hb hc]
  refine computeBoosted (k:=k) (i:=i) H.lo eq hc true _ pos (Kernel.choices C)
    (Ending.page b (i.val+1) (Event.width k) (Ending.library 28 b c) J F) ?_ ?_
  · exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  exact upperPage hu hn (by omega) hc (J:=J) (V:=totalBill k p (grouped b.val true))
    (fun _ _ => H.readyBill le_rfl hn) F x y (Badges.raised h)

def readyDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) :=
  Late.scale k i * (Load.unitCap k *
    readyTotal p (blockAt p) (p.val%4) (Event.width k) (i.val+1) bits C)

theorem readyAt (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44)
    (hp : 32 ≤ p.val) : Late.direct p k i ≤ readyDirect bits k i C p := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  exact fullReady eq hc bits C (by simp only [blockAt];omega) (Ending.Invoice.certified hp eq hc)

#print axioms readyAt
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
