import Uniform2754ChainOrderedProofNativeLibrary
import Uniform2754ChainPrefixProofFinalCost
import Uniform2754ChainPrefixProofShortBook
import Uniform2754ChainPrefixProofLastUpper
import Uniform2754ChainPrefixProofOffer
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


theorem upper {i : Fin 28} {N : ℕ} (eq : 4*b.val+c=p.val) (hc : c<4)
    (hn : i.val+1 ≤ N) (C : Cuts) (hb : 2 ≤ b.val)
    (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      result p b (Event.width k) (i.val+1) C (Ending.library N b c)) := by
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
    (Ending.page b (i.val+1) (Event.width k) (Ending.library N b c) J F) ?_ ?_
  · exact upperPool hu hn hb hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.packedBill (by omega) h) J
  intro x y g w h
  exact upperPage hu hn hb hc (J:=J) (V:=totalBill k p (grouped b.val true))
    (fun _ _ => H.fineBill) F x y (Badges.raised h)

def blockAt (j : Fin 44) : Fin 11 := ⟨j.val/4,by omega⟩
def upperPrice (N : ℕ) (k : Fin 3) (i : Fin 28) (C : Cuts) (p : Fin 44) :=
  Late.scale k i * (Load.unitCap k *
    result p (blockAt p) (Event.width k) (i.val+1) C (Ending.library N (blockAt p) (p.val%4)))

theorem byDate {N : ℕ} {i : Fin 28} (hn : i.val+1 ≤ N)
    (C : Cuts) (lo : 32 ≤ p.val) : Late.direct p k i ≤ upperPrice N k i C p := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  have hb : 8 ≤ (blockAt p).val := by simp only [blockAt];omega
  exact upper eq hc hn C (by omega) (Ending.Invoice.certified lo eq hc)

theorem allNumerical {N : ℕ} (hn : 28 ≤ N)
    (C : Fin 3 → Fin 28 → Cuts) (q : Fin 3 → Fin 28 → ℕ)
    (ok : (∑ k, ∑ i, q k i) ≤ 870209284)
    (paid : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      (∑ p : Fin 44, if 32 ≤ p.val then
        upperPrice N k i (C k i) p + Late.projected p k i + Late.incomplete p k i
        else 0) ≤ q k i) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  refine Late.PooledRows.fit q ok ?_
  intro k i hi
  exact Late.PooledRows.row (upperPrice N k i (C k i)) _
    (fun _ lo => byDate (by omega) _ lo) (paid k i hi)

#print axioms allNumerical
#print axioms byDate
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
