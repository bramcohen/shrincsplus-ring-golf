import Uniform2752NonceProduced
import ReaderWriterMiss2752
import Alias29Census

/-! Keep the actual paid failures through the successful output. See ReaderMaskPlan2752. -/
namespace Alias29.U2752.SignerLog.Reader
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open ShrincsGolf
set_option autoImplicit false
noncomputable def maskPlan (mark : Mark) (word : ℕ → BitVec 256)
    (mask : Place → Bool) : Plan where
  mark := mark
  word := word
  retained := mask
  failed i f := ∀ p, pick mark (word i) = some p →
    ∀ v, addrEq f v p → mask v = false
  excludes _ p _ h fail := fail p h

theorem mask_failure {mark : Mark} {word : ℕ → BitVec 256}
    {mask : Place → Bool} {i : ℕ} {f : Stage} {p : Place}
    (hit : pick mark (word i) = some p)
    (off : ∀ v, addrEq f v p → mask v = false) :
    (maskPlan mark word mask).failed i f := by
  intro q eq
  have same : q = p := Option.some.inj (eq.symm.trans hit)
  subst q
  exact off

#print axioms mask_failure
end Alias29.U2752.SignerLog.Reader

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

open _root_.Alias29.U2752.SignerLog.Reader (maskPlan mask_failure)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open Uniform2752.Digest.Payment (held)

namespace BankHistory

open Short2755.Primary.RootGame.Alias29.Census (keep)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt TopBank)
open _root_.Alias29.U2752.SignerLog.Refusal (Row)
open _root_.Alias29.U2752.Signer.Scan (reply)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)

def acceptedAt (f : Failures) (p : P) : Prop :=
  p ∈ keep f.leaf f.branch f.suffix f.top

def cutAt (f : Failures) (p : P) : Stage → Prop
  | .third => p.2.2.2 ∈ f.top
  | .second => p.2.2 ∈ f.suffix
  | .first => p.2 ∈ f.branch
  | .owner => p ∈ f.leaf

theorem maskExcluded {f : Failures} {v p : P} {k : Stage}
    (cut : cutAt f p k) (same : addrEq k v p) :
    held (acceptedAt f) v = false := by
  unfold held
  apply decide_eq_false
  intro on
  unfold acceptedAt keep at on
  have free := (Finset.mem_filter.mp on).2
  apply free
  cases k with
  | third => exact .inr (.inr (.inr ((show v.2.2.2 = p.2.2.2 from same).symm ▸ cut)))
  | second => exact .inr (.inr (.inl ((show v.2.2 = p.2.2 from same).symm ▸ cut)))
  | first => exact .inr (.inl ((show v.2 = p.2 from same).symm ▸ cut))
  | owner => exact .inl ((show v = p from same).symm ▸ cut)

theorem maskLive {f : Failures} {p : P} (leaf : p ∉ f.leaf) (branch : p.2 ∉ f.branch)
    (suffix : p.2.2 ∉ f.suffix) (top : p.2.2.2 ∉ f.top) :
    held (acceptedAt f) p = true := by
  unfold held
  apply decide_eq_true
  unfold acceptedAt keep
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
    h.elim leaf (fun i => i.elim branch (fun j => j.elim suffix top))⟩

#print axioms maskExcluded
#print axioms maskLive

def DispatchCuts (w : Trial K) (m : Message) (pair : Node × Node)
    (z : Signature CappedWriter.size) (f : Failures) : Prop :=
  ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
    ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z →
    ∀ x : Paid, x.sk = w.sk → x.h = w.h → x.m = m → x.roots = pair →
      Arrived x.entry x.h x.old → TopBank x.old →
      ∀ n c, Steps im (reply x.old x.a) n c x.t → c ≤ 413 →
        Arrived x.entry x.h x.t → Arrived x.t x.h T →
        ∀ row t, FailedAt x row t → Arrived t x.h T →
          cutAt f x.p (failedStage row)

def maskScan (m : Message) (pair : Node × Node) (accepted : P → Prop) :=
  maskPlan (mark pair) (answer (tailEntry w.sk m) w.h) (held accepted)

theorem maskBank (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (b : PanelData w) (accepted : P → Prop)
    (cells : ∀ i < 2^25, b.H (b.d.line (b.r m) i,m) =
      (maskScan w m pair accepted).scan.cell i)
    {f : Failures} (tag : accepted = acceptedAt f) (cuts : DispatchCuts w m pair z f)
    (live : held accepted (w.place m z) = true)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s)
    (prior : (maskScan w m pair accepted).Past i j fs) :
    opening b.d b.r b.H m = some (issuedKey w m z) := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨steps,c,u,step,cost,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨miss,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (prior.skip miss)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · have link := cuts T run halt buf x rfl rfl rfl rfl arr scan.2 steps c step cost
        here (here.peel run halt) row t failed ((here.trans failed.1).peel run halt)
      obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      have no : ∀ v, Uniform2752.PhysSelect.addrEq (failedStage row) v p →
          held accepted v = false := by
        intro v eq
        rw [tag]
        exact maskExcluded (p := p) (k := failedStage row) link eq
      have off : (maskScan w m pair accepted).failed i (failedStage row) :=
        mask_failure (mark := mark pair) (word := answer (tailEntry w.sk m) w.h)
          (mask := held accepted) (i := i) (selectPhys_some sel).1 no
      exact ih (i := i+1) (by omega) atE next (prior.retry sel off)
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.arrived) out.offer
      rw [buf] at salt
      have pos := selectedPlace w height token hi sel salt
      have on : (maskScan w m pair accepted).retained p = true := by
        rw [pos] at live
        exact live
      have win := prior.winner sel on b.d b.r b.H m (hi.trans_le b.room)
        (fun k hk => cells k (hk.trans_lt hi))
      have keyEq : issuedKey w m z =
          (b.d.line (b.r m) i,(maskScan w m pair accepted).scan.answer i) := by
        apply Prod.ext
        · exact salt.trans (Trial.panelSalt b m i hi)
        · change (w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))).toFin = _
          have line : Signer.IssueWire.wire.salt z = b.d.line (b.r m) i :=
            salt.trans (Trial.panelSalt b m i hi)
          rw [line,b.frame m i hi] <;> rfl
      exact win.lookup.trans (congrArg some keyEq.symm)

#print axioms maskBank
end BankHistory

namespace Installed.Signing
open BankHistory (maskScan acceptedAt DispatchCuts maskBank)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External (config)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open CappedWriter (size)
variable {Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {v : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash} {z : Signature size}

theorem Match.maskOpening (x : r.Match d h v B ω i j S) (off : r.selector = none)
    (height : v.P.h = 197) (token : v.P.T = 75723)
    (top : evalWithAnswerFn v.h (root scanFull v.sk) = some r.pair)
    (out : evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z)
    {f : Failures} (tag : r.accepted = acceptedAt f) (cuts : DispatchCuts v m r.pair z f)
    (live : held r.accepted (v.place m z) = true) :
    opening (config r.game) (starts r.salt) (r.digest d h) m = some (issuedKey v m z) := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement v.sk m v.h r.pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedBank top
  exact maskBank v height token top boot run halt buf (x.panel off) r.accepted
    (x.cells off m) tag cuts live (2^25) (i := 0) rfl arr scan (maskScan v m r.pair r.accepted).start

#print axioms Match.maskOpening
end Installed.Signing
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
