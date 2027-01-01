import Uniform2752NonceOneSidedSearch
import Uniform2752NonceMemberCarry

/-! NonceOneSidedRing2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Signer.Scan.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

variable {x y : Paid} {d e u v : MachineState}

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TopBank)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (chain)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)

def RingBackground (raw : RawTable) (h : Hash) (y : Paid) : Prop :=
  evalWithAnswerFn y.h (Top.leaves y.sk) =
    evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0) ∧
  TopReplay.CoeffAt y.sk raw y.h ∧ TopReplay.Scheduled raw h y.h ∧
  ∀ q, DirectGate.Direct q → y.h q = h q

variable {raw : RawTable} {h : Hash}

open _root_.Alias29.U2752.LogHeap.Logical.Traverse (SearchPublic)

/-- NoncePublicClosure2752. A witness constrained only on public upper reads. -/
def PublicEligible (raw : RawTable) (h : Hash) (x : Paid) : Prop :=
  (∃ d e u, Launch x d e ∧ RingCut x d e u) ∧
  evalWithAnswerFn x.h (Top.leaves x.sk) =
    evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0) ∧
  TopReplay.CoeffAt x.sk raw x.h ∧ TopReplay.Scheduled raw h x.h ∧
  ∀ q, SearchPublic q → x.h q = h q

theorem EligiblePaid.toPublic (ex : EligiblePaid raw h x) : PublicEligible raw h x :=
  ⟨ex.1,ex.2.1,ex.2.2.1,ex.2.2.2.1,fun q hq => ex.2.2.2.2 q hq.1⟩

/-- NonceAwayEligibility2752. Only the public owner-independent reads enter the comparison. -/
theorem PublicEligible.publicRing {d' e' : MachineState} (ex : PublicEligible raw h x)
    (place : x.p = y.p) (cy : TopReplay.CoeffAt y.sk raw y.h)
    (sy : TopReplay.Scheduled raw h y.h)
    (pass : evalWithAnswerFn x.h (Top.fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (Top.fullPass (inputLeaves y.h y.sk)))
    (agree : ∀ q, SearchPublic q → y.h q = x.h q)
    (ly : Launch y d' e') (arr : Arrived y.t y.h e') :
    (∃ u, RingCut y d' e' u) ∧ (result x .ht0).2.2 = (result y .ht0).2.2 := by
  obtain ⟨⟨d,e,_,lx,cx'⟩,_,cx,sx,_⟩ := ex
  obtain ⟨top,_⟩ := topFields lx ly place pass
  have target : e.getMem 0x18f0 = e'.getMem 0x18f0 := by
    rw [lx.top.target,ly.top.target,top.2]
  have step (k : Attached.Layer) {a b t : MachineState}
      (other : Search y d' e' k (input y k) a b t) (inc : input x k = input y k) :
      (result x k).2 = (result y k).2 ∧ (result y k).2.1 = true := by
    obtain ⟨_,_,_,search,one⟩ := ringSearches cx' k
    have eq := search.resultAcrossEntry other.entry one lx ly place cx cy sx sy
      agree target inc
    exact ⟨eq,by rw [← eq]; exact search.tag.mpr one⟩
  rcases chain ly arr with ⟨k,t,a,b,path,search,zero⟩ | cut
  · have inc : input x k = input y k := by
      cases path with
      | top _ => rfl
      | mid _ high => exact congrArg Prod.snd (step .ht2 high.search rfl).1
      | low prev mid =>
        cases prev with
        | mid _ high =>
          have eq := (step .ht2 high.search rfl).1
          exact congrArg Prod.snd (step .ht1 mid.search (congrArg Prod.snd eq)).1
    have one := search.tag.mp (step k search inc).2
    exact absurd (zero.symm.trans one) (by decide)
  · refine ⟨cut,?_⟩
    obtain ⟨_,done⟩ := cut
    have success (k : Attached.Layer) (inc : input x k = input y k) :
        (result x k).2.2 = (result y k).2.2 := by
      obtain ⟨_,_,_,search,_⟩ := ringSearches done k
      exact congrArg Prod.snd (step k search inc).1
    exact success .ht0 (success .ht1 (success .ht2 rfl))

theorem EligiblePaid.publicRing {d' e' : MachineState} (ex : EligiblePaid raw h x)
    (place : x.p = y.p) (cy : TopReplay.CoeffAt y.sk raw y.h)
    (sy : TopReplay.Scheduled raw h y.h)
    (pass : evalWithAnswerFn x.h (Top.fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (Top.fullPass (inputLeaves y.h y.sk)))
    (agree : ∀ q, SearchPublic q → y.h q = x.h q)
    (ly : Launch y d' e') (arr : Arrived y.t y.h e') :
    (∃ u, RingCut y d' e' u) ∧ (result x .ht0).2.2 = (result y .ht0).2.2 :=
  ex.toPublic.publicRing place cy sy pass agree ly arr

#print axioms EligiblePaid.toPublic
#print axioms PublicEligible.publicRing

theorem EligiblePaid.ringAcrossEntry {d' e' : MachineState} (ex : EligiblePaid raw h x)
    (place : x.p = y.p) (bg : RingBackground raw h y) (ly : Launch y d' e')
    (arr : Arrived y.t y.h e') : ∃ u, RingCut y d' e' u := by
  have lvx := ex.2.1
  have dx := ex.2.2.2.2
  obtain ⟨lvy,cy,sy,dy⟩ := bg
  have pass : evalWithAnswerFn x.h (Top.fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (Top.fullPass (inputLeaves y.h y.sk)) := by
    unfold inputLeaves
    rw [lvx.trans lvy.symm]
    exact TopReplay.passRead _ _ _ (fun t ht => (dx t ht).trans (dy t ht).symm)
  exact (ex.publicRing place cy sy pass
    (fun q hq => (dy q hq.1).trans (dx q hq.1).symm) ly arr).1

#print axioms EligiblePaid.publicRing
theorem EligiblePaid.acrossBank (ex : EligiblePaid raw h x) (place : x.p = y.p)
    (bg : RingBackground raw h y) (bank : TopBank y.old) :
    EligiblePaid raw h y ∧ (result x .ht0).2.2 = (result y .ht0).2.2 := by
  obtain ⟨d',e',_,_,steps,_,_,ly⟩ := LogCap.BootProof.physicalLaunchGoal y bank
  obtain ⟨u,cut⟩ := ex.ringAcrossEntry place bg ly (.steps steps (.next rfl))
  have ey : EligiblePaid raw h y := ⟨⟨d',e',u,ly,cut⟩,bg⟩
  exact ⟨ey,ex.carry ey place⟩

#print axioms EligiblePaid.ringAcrossEntry
#print axioms EligiblePaid.acrossBank
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
