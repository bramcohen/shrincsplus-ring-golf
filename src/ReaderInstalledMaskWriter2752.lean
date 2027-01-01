import ReaderInstalledActive2752
import Alias29Census

/-! Masked plan, upper failed-visit zero-bit projection, and active writer for the ordinary panel.
See docs/reduction/AuditReaderMask2752.md and ReaderMaskPlan2752.md. -/
namespace Alias29.U2752.SignerLog.Reader
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Digest.Payment (held)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29 (Census)
open Alias29 (S0 S1 S2 S3)
open Alias29.U2754.Digest (X)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

def maskPlan (mark : Mark) (word : ℕ → BitVec 256)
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

def inZeroSet (a : Finset (S0 X)) (b : Finset (S1 X))
    (c : Finset (S2 X)) (d : Finset S3) : Stage → Place → Prop
  | .third, p => p.2.2.2 ∈ d
  | .second, p => p.2.2 ∈ c
  | .first, p => p.2 ∈ b
  | .owner, p => p ∈ a

theorem keep_false_of_zero {a : Finset (S0 X)} {b : Finset (S1 X)}
    {c : Finset (S2 X)} {d : Finset S3} {f : Stage} {p v : Place}
    (zero : inZeroSet a b c d f p) (eq : addrEq f v p) :
    held (fun q => q ∈ Census.keep a b c d) v = false := by
  apply decide_eq_false
  intro hv
  have hmem := (Finset.mem_filter.mp hv).2
  cases f with
  | third =>
    have hz : v.2.2.2 ∈ d := by rw [show v.2.2.2 = p.2.2.2 from eq]; exact zero
    exact hmem (.inr (.inr (.inr hz)))
  | second =>
    have hz : v.2.2 ∈ c := by rw [show v.2.2 = p.2.2 from eq]; exact zero
    exact hmem (.inr (.inr (.inl hz)))
  | first =>
    have hz : v.2 ∈ b := by rw [show v.2 = p.2 from eq]; exact zero
    exact hmem (.inr (.inl hz))
  | owner =>
    have hz : v ∈ a := by rw [show v = p from eq]; exact zero
    exact hmem (.inl hz)

theorem mask_failure_of_zero {a : Finset (S0 X)} {b : Finset (S1 X)}
    {c : Finset (S2 X)} {d : Finset S3} {mark : Mark} {word : ℕ → BitVec 256}
    {i : ℕ} {f : Stage} {p : Place}
    (hit : pick mark (word i) = some p) (zero : inZeroSet a b c d f p) :
    (maskPlan mark word (held (fun q => q ∈ Census.keep a b c d))).failed i f :=
  mask_failure hit (fun _ eq => keep_false_of_zero zero eq)

#print axioms mask_failure
#print axioms keep_false_of_zero
#print axioms mask_failure_of_zero
end
end Alias29.U2752.SignerLog.Reader

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open ReaderService (TicketRow Panel)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.LogCap.BootProof (Returned physicalBootGoal)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer
  (from_offer from_result fields_iff PaymentsB from_banked)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Reader (Plan maskPlan mask_failure)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open _root_.Alias29.U2752.SignerLog.Refusal (Row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ScanB ReturnedOffer FailedAt paidSplit Visit)
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held kept_of_pick)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {K : Type} (w : Trial K) (b : PanelData w)

def PreparedMasked (es : History size) (m : Message) (rel : K × Coord → Bool)
    (z : Signature size) (T : MachineState) : Prop :=
  ∃ tree s (a : Plan), Arrived (tailEntry w.sk m) w.h s ∧
    ScanB (tailEntry w.sk m) tree w.h a.mark [] 0 0 s ∧
    (∀ i, a.word i = w.h (SaltWire.index (tailEntry w.sk m) w.h i)) ∧
    (∀ i < 2^25, b.H (b.d.line (b.r m) i,m) = a.scan.cell i) ∧
    (∀ i < 2^25, ∀ p, pick a.mark (a.word i) = some p →
      Signer.IssueWire.wire.salt z = b.d.line (b.r m) i →
      w.kept (w.readPlace a i) → a.retained p = true) ∧
    PaymentsB (tailEntry w.sk m) tree T w.h a (w.Offered b es m rel a)

theorem replyMasked (es : History size) (m : Message) (rel : K × Coord → Bool)
    (boot : _root_.Alias29.U2752.SignFloor.BootGoal) {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
    (kept : w.kept (w.place m z))
    (prep : ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
      readOutput sub.sizes sub.layout .sign T = z →
      PreparedMasked w b es m rel z T) :
    w.p.sign es m (LogStep.currentView w.p w.x es m rel) = some z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result boot out
  obtain ⟨tree,s,a,arr,ready,words,cells,live,payments⟩ := prep T run halt buf
  obtain ⟨i,j,fs,p,act,past,sel,s₀,y,k,r,f,atY,fields⟩ :=
    from_banked run halt words payments arr ⟨[],ready⟩
  have hi : i < 2^25 := by have := act.2; omega
  obtain ⟨path,tail,_,packed,salt⟩ := from_offer run halt atY f
  rw [buf] at salt packed
  have on : a.retained p = true := by
    apply live i hi p (selectPhys_some sel).1 salt
    unfold Trial.place at kept
    rw [salt,b.frame m i hi,← words i] at kept
    exact kept
  have win := past.winner sel on b.d b.r b.H m (hi.trans_le b.room)
    (fun j hj => cells j (hj.trans_lt hi))
  obtain ⟨v,payload,equal⟩ := fields on path tail
  rw [b.sign,win.lookup,payload,VerifierRelease.same_bytes equal,← packed]

structure InstalledMasked (m : Message) (pair : Node × Node) (tree : MachineState)
    (accepted : Place → Prop) : Prop where
  height : w.P.h = 197
  token : w.P.T = 75723
  top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair
  boot : Returned w.sk m w.h pair tree
  incl : ∀ p, w.kept p → accepted p
  cells : ∀ i < 2^25, b.H (b.d.line (b.r m) i,m) =
    (pick (mark pair) (answer (tailEntry w.sk m) w.h i)).bind fun p =>
      if held accepted p then some (answer (tailEntry w.sk m) w.h i).toFin else none

def InstalledMasked.plan {m : Message} {pair : Node × Node} {tree : MachineState}
    {accepted : Place → Prop} (_ : InstalledMasked w b m pair tree accepted) : Plan :=
  maskPlan (mark pair) (answer (tailEntry w.sk m) w.h) (held accepted)

theorem fieldsOfOutputMasked (es : History size) (m : Message) (rel : K × Coord → Bool)
    (rows : TicketRow.Table) (base : Panel size K)
    (panel : b.panel = TicketRow.panel rows base)
    {pair tree accepted} (d : InstalledMasked w b m pair tree accepted)
    (visits : OutputRows w rows m) {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
    (kept : w.kept (w.place m z)) :
    w.FieldsAtReturn b es m rel d.plan := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  have visit := visits z out kept T run halt buf
  intro x _ _ _ _ _ s t _ here f _
  have hi : x.i < 2^25 := by have := x.scan.live.2; omega
  obtain ⟨_,_,_,_,salt⟩ := from_offer run halt here f
  rw [buf] at salt
  have keyEq : issuedKey w m z = (b.d.line (b.r m) x.i,d.plan.scan.answer x.i) := by
    apply Prod.ext
    · exact salt
    · change (w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))).toFin = _
      rw [salt,b.frame m x.i hi] <;> rfl
  rw [keyEq] at visit
  apply (fields_iff run halt here f _).mpr
  rw [panel]
  exact visit.result

theorem preparedOfMasked (es : History size) (m : Message) (rel : K × Coord → Bool)
    {pair tree accepted} (d : InstalledMasked w b m pair tree accepted)
    (service : w.FieldsAtReturn b es m rel d.plan)
    {z : Signature size} {T : MachineState}
    (failZero : ∀ (x : Paid) (r : Row) (t : MachineState),
      x.sk = w.sk → x.m = m → x.h = w.h → FailedAt x r t →
      ∀ v, addrEq (failedStage r) v x.p → held accepted v = false) :
    PreparedMasked w b es m rel z T := by
  obtain ⟨arr,scan,start,front⟩ := d.boot.arrivedBank d.top
  refine ⟨tree,_,d.plan,arr,scan,fun _ => rfl,d.cells,?_,?_⟩
  · intro i _ p hit _ keep
    have hp : held w.kept p = true :=
      kept_of_pick d.height d.token hit (kept := w.kept) keep
    exact decide_eq_true (d.incl p (of_decide_eq_true hp))
  · intro i j fs old past atScan p sel u pay n c steps _ _
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,old,u,p,d.top,d.boot,front,start,atScan.1,sel,pay⟩
    rcases paidSplit x atScan.2 with ⟨r,t,failed,_⟩ | ⟨s,t,out⟩
    · obtain ⟨toT,back,zero,bank,outEq⟩ := failed
      refine .inl ⟨t,r,toT,back,zero,bank,?_⟩
      exact mask_failure (selectPhys_some sel).1
        (failZero x r t rfl rfl rfl ⟨toT,back,zero,bank,outEq⟩)
    · have hi : i < 2^25 := by have := atScan.1.live.2; omega
      have salt : x.r = b.d.line (b.r m) x.i := Trial.panelSalt b m i hi
      have here := (past.scan atScan.1 steps).trans out.arrived
      have f := out.offer
      rw [salt] at f
      exact .inr ⟨s,t,Signer.Scan.PathWire.profile x.p,x.rowIndex,f,here,
        service x rfl rfl rfl rfl salt s t out here f⟩

def ActiveMaskedRows (rows : TicketRow.Table) (i : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
    (∃ pair tree accepted, InstalledMasked w b m pair tree accepted ∧
      ∀ (x : Paid) (r : Row) (t : MachineState),
        x.sk = w.sk → x.m = m → x.h = w.h → FailedAt x r t →
        ∀ v, addrEq (failedStage r) v x.p → held accepted v = false) ∧
    OutputRows w rows m

theorem priorOfMaskedRows (rows : TicketRow.Table) (base : Panel size K)
    (panel : b.panel = TicketRow.panel rows base)
    {i : ℕ} (ag : w.Agree i) (act : w.Active i) (supply : ActiveMaskedRows w b rows i)
    (sign : IsSign w.p w.tree w.x i) : w.Agree (i+1) := by
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,kept⟩ := act m k es rel node
  obtain ⟨⟨pair,tree,accepted,d,failZero⟩,visits⟩ := supply m k es rel node
  have fields := fieldsOfOutputMasked w b es m rel rows base panel d visits out kept
  apply trialNext w ag
  rw [node]
  apply (LogStep.sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (replyMasked w b es m rel physicalBootGoal out kept
    (fun _ _ _ _ => preparedOfMasked w b es m rel d fields failZero)).trans out.symm

theorem splitOfMaskedRows (rows : TicketRow.Table) (base : Panel size K)
    (panel : b.panel = TicketRow.panel rows base)
    (input : ∀ i < w.N, w.Clear → w.Agree i → w.Active i →
      IsSign w.p w.tree w.x i → ActiveMaskedRows w b rows i) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N := by
  refine signSplitKG_launch programs w.sk w.h w.p w.tree w.x w.N w.Keep w.E
    w.Active w.Fits ?_ w.fits
  intro keep gen off i hi ag sign act
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,kept⟩ := act m k es rel node
  obtain ⟨⟨pair,tree,accepted,d,failZero⟩,visits⟩ :=
    input i hi ⟨keep,gen,off⟩ ag act ⟨m,k,es,rel,node⟩ m k es rel node
  have fields := fieldsOfOutputMasked w b es m rel rows base panel d visits out kept
  rw [node]
  apply (LogStep.sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (replyMasked w b es m rel physicalBootGoal out kept
    (fun _ _ _ _ => preparedOfMasked w b es m rel d fields failZero)).trans out.symm

#print axioms replyMasked
#print axioms fieldsOfOutputMasked
#print axioms preparedOfMasked
#print axioms priorOfMaskedRows
#print axioms splitOfMaskedRows
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
