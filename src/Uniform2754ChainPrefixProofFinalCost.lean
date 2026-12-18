import Uniform2754ChainOrderedProofNativeProviders
import Uniform2754ChainPrefixProofReduced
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

def pricedPage {N : ℕ} (p : Fin 44) (b : Fin 11) (u n : ℕ) (A : Library N) :=
  Ending.page b n u A (fun w => Ending.Invoice.fine n w p) (fun _ r => Ending.Invoice.packed n r p)

def result {N : ℕ} (p : Fin 44) (b : Fin 11) (u n : ℕ) (C : Cuts) (A : Library N) :=
  (startBoosted u n b C (pricedPage p b u n A):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem priced {i : Fin 28} {N : ℕ} (eq : 4*b.val+c=p.val) (hc : c<4)
    (hn : i.val+1 ≤ N) (C : Cuts) (A : Library N)
    (cert : Complete N (i.val+1) b c (Event.width k) A)
    (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      result p b (Event.width k) (i.val+1) C A) := by
  have hd : 0 < Ending.Invoice.denominator (i.val+1) := by unfold Ending.Invoice.denominator;positivity
  have hu := widthOK k
  have pos : 0 < Mixed.Packed.scale (Event.width k) b.val (i.val+1)
      (Ending.Invoice.denominator (i.val+1)) := by
    have h := (limits b.val).1
    have hd' := Mixed.Packed.denPos hu b.val
    unfold Mixed.Packed.scale Mixed.denominator
    positivity
  let J := fun w => Ending.Invoice.fine (i.val+1) w p
  let F := fun (_ : ℕ) r => Ending.Invoice.packed (i.val+1) r p
  unfold result pricedPage
  refine computeBoosted (k:=k) (i:=i) H.lo eq hc true _ pos C
    (Ending.page b (i.val+1) (Event.width k) A J F) ?_ ?_
  · exact controlPage hu hn cert (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.packedBill (by omega) h) J
  intro x y g w h
  exact pricePage hu hn cert (J:=J) (V:=totalBill k p (grouped b.val true))
    (fun _ _ => H.fineBill) F x y (Badges.raised h)

#print axioms priced
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
