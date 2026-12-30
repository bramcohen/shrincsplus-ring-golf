import R3uReturn2752
import SignLogA5Triples2752

/-! See R3uCut2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Alias29.U2752.SignerLog.Scan (lowerRow)
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex missPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.LogHeap.Logical (Source source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber PaidMiss)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.CountScreen (newCT)
variable {l : Layer} {p y : Place} {h : Hash}
  {old decoded o s v w u : MachineState} {n k m : ℕ}

open SignerLog.Scan.TargetStages.Issue (Endpoint)
open SignerLog.Scan.TargetStages.Retry.A5 (Builder)
open SignerLog.Scan.Offers (after_builder begin_search)

theorem cut_endpoint {cut : MachineState → Prop}
    (start : Prefix SignerLog.image h cut s w n)
    (full : Prefix SignerLog.image h cut s u m)
    (endpoint : Endpoint SignerLog.image cut u) :
    Prefix SignerLog.image h cut w u (m-n) := by
  have endAt := full.finish endpoint (Nat.le_add_right m n)
  rw [start m] at endAt
  have steps := (Prod.mk.inj endAt).2
  have le : n ≤ m := by rw [← steps]; exact Nat.le_add_right _ _
  intro b
  have eq := full b
  rw [show b+m = b+(m-n)+n by omega,start (b+(m-n))] at eq
  obtain ⟨state,count⟩ := Prod.mk.inj eq
  exact Prod.ext state (by simp only at count ⊢; omega)

theorem recorded_cut {D : Finset Query} {t : Tri (layerNumber l).val}
    {c : Fin (newCT (layerNumber l).succ.val)} {qs : List Query}
    {block : Cell D (addr (index (layerNumber l)).val p) → Ans}
    (all : fullBlock block h)
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p)
    (req : Request LogCap.extra old decoded y n k l o)
    (tab : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem o))
    (carry : (o.getMem 0x18f0).toNat = c.val)
    (build : Builder h l o v qs) (tagged : storesTri l v t)
    (path : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) o u m)
    (back : u.pc = resultPC l) (zero : u.getReg .x10 = 0) :
    recordedZero p l t c block := by
  obtain ⟨z,exitPath,miss⟩ := extend_zero path back zero
  obtain ⟨a,lead,built⟩ := build.cut
  obtain ⟨pc,env,pad,_⟩ := after_builder req tab lead built
  obtain ⟨r,setup,first,_,_⟩ := begin_search h pc env pad
  obtain ⟨i,front,_,_⟩ := build.path
  obtain ⟨j,_,seek,_,_⟩ := setup.path
  have tail := cut_endpoint (front.trans seek) exitPath (.inl (.inr (.inl miss)))
  exact ⟨h,all,y,old,decoded,o,a,v,r,z,n,k,_,same,req,tab,carry,lead,built,
    tagged_source same req lead built tagged,first,tail,miss⟩

#print axioms cut_endpoint
#print axioms recorded_cut
end Uniform2752.Reuse.Mask.LogRows
end
