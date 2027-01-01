import ReaderInstalledOutput2752
import Uniform2752NonceReturnChoice
import Uniform2752NonceOffered
import SignLogRetainedWords2752

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open RiscvZkvm.Rv64
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanB paidSplit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open _root_.Alias29.Contest
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index
variable {m : Message} {tree T : MachineState} {pair : Node × Node}


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ReturnedOffer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss topAgreement)

section
open ReaderService (TicketRow)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)

theorem paidPack {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) (here : Arrived x.entry x.h x.t)
    (run : Arrived x.entry x.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (q : TicketRow.Key) (first : q.1 = Signer.IssueWire.wire.salt z) :
    ∃ row : TicketRow, row.pack q = some z := by
  have atI := here.trans out.arrived
  obtain ⟨_,_,_,_,salt⟩ := from_offer run halt atI out.offer
  rw [buf] at salt
  obtain ⟨d,w₀,u,beg,a,b,right,y,r,head,front,launch,held⟩ := out.keptHead
  have packed := head.buffer front launch held x.rootWords run halt atI
  let l := r.reads
  let row : TicketRow := ⟨profileIndex r.a,fun i _ => l.saved i,l.left,l.right,l.bank,
    l.nonce,l.ring,l.root,l.leaf,r.o⟩
  have src : row.Sources q (profileIndex r.a) r.reads r.o := by
    refine ⟨rfl,?_,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    change q.1.val = (SignerLog.CapIssue.salt x.entry x.h x.n).val
    rw [x.salt_eq,first,salt]
  refine ⟨row,src.result (fun _ _ => rfl) ?_⟩
  exact packed.trans (congrArg some buf)

theorem bankPack
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) :
    ∃ row : TicketRow, row.pack (issuedKey w m z) = some z := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨_,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next
    · exact paidPack out here run halt buf (issuedKey w m z) rfl

theorem issuedPack {m : Message} {z : Signature CappedWriter.size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ row : TicketRow, row.pack (issuedKey w m z) = some z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
  exact bankPack w top boot run halt buf (2^25) (i := 0) rfl arr scan

#print axioms paidPack
#print axioms bankPack
#print axioms issuedPack
end

section
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
namespace BankHistory

def Blocked (m : Message) (b : Node × Node) (v : P) :=
  ∃ (x : Paid) r t, x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = b ∧
    Arrived x.entry x.h x.t ∧ FailedAt x r t ∧
    evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r) ∧
    addrEq (failedStage r) v x.p

def picked (m : Message) (b : Node × Node) (i : ℕ) :=
  pick (mark b) (answer (tailEntry w.sk m) w.h i)

def Earlier (m : Message) (b : Node × Node) (i : ℕ) :=
  ∀ k < i, ∀ v, picked w m b k = some v → Blocked w m b v

structure Past (m : Message) (b : Node × Node) (i : ℕ) (fs : Uniform2752.Loop.History P) : Prop where
  old : ∀ v, excluded fs v → Blocked w m b v
  past : Earlier w m b i

variable {w} {i : ℕ} {fs : Uniform2752.Loop.History P} {p : P}

theorem start : Past w m pair 0 [] :=
  ⟨by rintro v ⟨e,mem,_⟩; cases mem,fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Past.skip (a : Past w m pair i fs)
    (miss : selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = none) :
    Past w m pair (i+1) fs := by
  refine ⟨a.old,?_⟩
  intro k hk v hit
  by_cases eq : k = i
  · subst k
    apply a.old
    by_contra off
    unfold picked at hit
    simp [selectPhys,hit,off] at miss
  exact a.past k (by omega) v hit

theorem Past.fail (a : Past w m pair i fs)
    (sel : selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p)
    (f : Uniform2754.Calls.Digest.Stage)
    (block : ∀ v, addrEq f v p → Blocked w m pair v) :
    Past w m pair (i+1) ((p,f)::fs) := by
  constructor
  · rintro v ⟨e,mem,eq⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact block v eq
    exact a.old v ⟨e,old,eq⟩
  intro k hk v hit
  by_cases eq : k = i
  · subst k
    have vp := Option.some.inj (hit.symm.trans (selectPhys_some sel).1)
    subst v
    exact block p (by cases f <;> rfl)
  exact a.past k (by omega) v hit

#print axioms start
#print axioms Past.skip
#print axioms Past.fail
end BankHistory
end

section
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
namespace BankHistory

def Winner (m : Message) (b : Node × Node) (z : Signature CappedWriter.size) :=
  ∃ i < 2^25, Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h i ∧
    picked w m b i = some (w.place m z) ∧ Earlier w m b i ∧
    ∃ (x : Paid) v t, x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = b ∧
      x.i = i ∧ x.p = w.place m z ∧ Arrived x.entry x.h x.t ∧ ReturnedOffer x v t

theorem bankWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) (prior : Past w m pair i fs) :
    Winner w m pair z := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨miss,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (prior.skip miss)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · have save := failed
      obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next (prior.fail sel (failedStage row)
        (fun v eq => ⟨x,row,t,rfl,rfl,rfl,rfl,here,save,bad,eq⟩))
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.arrived) out.offer
      rw [buf] at salt
      have pos := selectedPlace w height token hi sel salt
      refine ⟨i,hi,salt,?_,prior.past,x,v,t,rfl,rfl,rfl,rfl,rfl,pos.symm,here,out⟩
      rw [pos]
      exact (selectPhys_some sel).1


theorem issuedWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    {m : Message} {z : Signature CappedWriter.size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    Winner w m pair z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
  exact bankWinner w height token top boot run halt buf (2^25) (i := 0) rfl arr scan start

#print axioms bankWinner
#print axioms issuedWinner
end BankHistory
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
