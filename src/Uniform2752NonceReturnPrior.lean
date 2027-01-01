import Uniform2752NonceReturnRelation
import Uniform2752NonceTopPopulation
import ReaderPhysicalTrial2752
import SignLogTargetTape2752

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

section
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]


def returnSource (t : Member F T a D R) : ReturnChoice.Source Supplier.Var :=
  let r := scanRows rows rules hb t
  ⟨(compiled (scanRows rows rules hb) Q t).menu,r.seed,ordinaryHash t,
    t.val.2.1.1,r.signing.salt,r.signing.pair⟩

def returnInput (t : Member F T a D R) : SignedRow Supplier.Var :=
  let r := rows t
  {r with signing := (returnSource rows rules hb Q t).install D r.signing}

abbrev returnRows := scanRows (returnInput rows rules hb Q) rules hb

def ReturnAgreement : Prop :=
  ∀ t, let L := (returnSource rows rules hb Q t).returns D
       ReturnChoice.Salts L ∧ ReturnChoice.BytesAgree L

theorem returnPrior (inside : trialSites a Q ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (ok : ReturnAgreement rows rules hb Q) :
    PriorEvidence (returnRows rows rules hb Q) Q sites back inside := by
  intro z u w r n _ _ act sign
  let rs := returnRows rows rules hb Q
  let ω : {o // (installedDraw rs Q sites back).usable o} := ⟨z.1,u⟩
  let t := indexAt rs Q sites back ω
  let s := returnSource rows rules hb Q t
  have scan := scanOfMembers (returnInput rows rules hb Q) rules hb Q sites back ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have fit : s.Fits D w :=
    s.fitted (r := r) (w := w) (B := installedDraw rs Q sites back)
      (ω := ω) (i := z.2.1) (j := z.2.2) x rfl rfl
      (installedCoeff rs Q sites back ω z.2.1 z.2.2) (activeTop act sign scan)
  exact s.prior fit (ok t).1 (ok t).2 (scanRows rows rules hb t).signing n

#print axioms returnPrior
end SignedRow
end

section
namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]


abbrev selectedRows := returnRows rows rules (bank a Q) Q

theorem selectedPopulation (rep : T.Represents keys)
    (room : Room (selectedRows Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows)
    (ok : ReturnAgreement rows rules (bank a Q) Q) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (selectedRows Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (selectedRows Q rows rules) Q (sites a Q))),
      PoolBounds (scanInput (returnInput rows rules (bank a Q) Q)) rules (bank a Q) Q (sites a Q) b (trials a Q) u := by
  obtain ⟨b,u,give⟩ := scannedPopulation Q (returnInput rows rules (bank a Q) Q) rules rep room traceOK
  exact ⟨b,u,give (returnPrior rows rules (bank a Q) Q (sites a Q) b
    (trials a Q) (messages a Q) ok)⟩

#print axioms selectedPopulation
end SignedRow
end

open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReturnChoice.Source
open _root_.Alias29.Contest.SaltWire (index)
open _root_.Alias29.U2752.LogCap (tailEntry saltAt answer)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open BankHistory (picked Blocked Winner issuedWinner)
variable {V : Type} {D : Finset Query} {s : Source V} {w v : Trial Empty}
  {m : Message} {z : Signature size}

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer Front Launch Held Retained KeptHead)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)

section
variable {l r : Receipt} {n : Message} {q : Key} {y : Signature size}

def HeadAgreement (s : Source V) (D : Finset Query) :=
  ∀ (w v : Trial Empty), s.Fits D w → s.Fits D v →
    ∀ m n z y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) → evalWithAnswerFn v.h (programs .sign (v.sk,n)) = some y →
      v.kept (v.place n y) → ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y → l.Shared r → l.Fields r

theorem bytesOfHeads (ok : s.HeadAgreement D) : BytesAgree (s.returns D) := by
  rintro m n q z y ⟨w,a,left,k,eq⟩ ⟨v,b,right,h,other⟩
  obtain ⟨l,al⟩ := receiptOf a left
  obtain ⟨r,br⟩ := receiptOf b right
  rw [← eq] at al
  rw [← other] at br
  have common := al.shared br
  exact common.sameBytes (ok w v a b m n z y left k right h q eq other l r al br common)
    al.bytes br.bytes

theorem consistentOfHeads (ex : s.Exclusion D) (ok : s.HeadAgreement D) :
    consistent (s.returns D) :=
  ⟨saltsOfExclusion ex,bytesOfHeads ok,s.packable D⟩

#print axioms bytesOfHeads
#print axioms consistentOfHeads

end

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Witness planOfRetained planOfRetained_failed)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.Digest (pick)

theorem notBlocked {p : P} {b : Node × Node} {sa : Salt} {a : BitVec 256}
    (sel : pick (mark b) a = some p)
    (win : evalWithAnswerFn w.h (visit w.sk m sa a p) = Sum.inr ()) :
    ¬ Blocked w m b p := by
  rintro ⟨x,row,t,sk,h,em,roots,_,_,bad,addr⟩
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness x.sk x.m (mark x.roots) x.h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    rw [sk,em,roots,h]
    exact ⟨(sa,a),sel,win⟩
  let plan := planOfRetained x.top x.returned live (fun _ => x.a) (fun _ => x.r)
  have hit : pick (mark x.roots) x.a = some x.p := (selectPhys_some x.selected).1
  have fail : plan.failed 0 (failedStage row) :=
    (planOfRetained_failed x.top x.returned live (fun _ => x.a) (fun _ => x.r)
      0 (failedStage row)).mpr ⟨x.p,hit,bad⟩
  have off : keep p = false := plan.excludes 0 x.p (failedStage row) hit fail p addr
  simp [keep] at off

theorem Receipt.At.picks {l : Receipt} {q : Key} (a : l.At s w m q z) :
    pick (mark s.pair) l.x.a = some (w.place m z) := by
  rw [← a.roots,← a.place]
  exact (selectPhys_some l.x.selected).1

theorem Receipt.At.won {l : Receipt} {q : Key} (a : l.At s w m q z) :
    evalWithAnswerFn w.h (visit w.sk m l.x.r l.x.a (w.place m z)) = Sum.inr () := by
  have win := l.offer.visitSuccess
  rw [a.hash,a.sk,a.message,a.place] at win
  exact win

theorem selfExclusion (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ¬ Blocked w m s.pair (w.place m z) := by
  obtain ⟨l,a⟩ := receiptOf fit out
  exact notBlocked a.picks a.won

#print axioms notBlocked
#print axioms Receipt.At.picks
#print axioms Receipt.At.won
#print axioms selfExclusion

def Transfers (s : Source V) (D : Finset Query) :=
  ∀ w v, s.Fits D w → s.Fits D v → ∀ m y z,
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) →
    evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z →
    v.kept (v.place m z) →
    ∀ l : Receipt, l.At s v m (issuedKey v m z) z →
      evalWithAnswerFn v.h (visit v.sk m l.x.r l.x.a (v.place m z)) = Sum.inr () →
      evalWithAnswerFn w.h (visit w.sk m l.x.r l.x.a (v.place m z)) = Sum.inr ()

theorem exclusionOfTransfer (tr : s.Transfers D) : s.Exclusion D := by
  intro w v a b m y z left k right h
  obtain ⟨l,r⟩ := receiptOf b right
  exact notBlocked r.picks (tr w v a b m y z left k right h l r r.won)

theorem recordedOfTransfer (tr : s.Transfers D) (fields : s.HeadAgreement D) :
    records (s.returns D) (ReturnChoice.salt (s.returns D)) (rows (s.returns D)) :=
  record _ (consistentOfHeads (exclusionOfTransfer tr) fields)

#print axioms exclusionOfTransfer
#print axioms recordedOfTransfer

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (off_agree visit_off)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (FirstTrial firstHash firstHash_off hasOffer_iff firstPaid)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (retainedIndexed)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open Count (Shot Reading shot_iff)
variable {sk : SecretKey} {h : Hash} {p : P} {b : Node × Node} {a d : BitVec 256}

theorem changeInput (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (next : pick (mark b) d = some p)
    {sa : Salt} (sb : Salt) (win : evalWithAnswerFn h (visit sk m sa a p) = Sum.inr ()) :
    evalWithAnswerFn h (visit sk m sb d p) = Sum.inr () := by
  obtain ⟨tree,boot⟩ := (topAgreement sk m h b top).returned
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness sk m (mark b) h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    exact ⟨(sa,a),hit,win⟩
  have rows := retainedIndexed top boot live (fun _ => d) (fun _ => sb) (fun _ => True)
  exact (rows.tested 0 trivial next (show keep p = true by simp [keep])).2

theorem normalizedShot {x : Paid} (trial : FirstTrial x sk m h b a p)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (sa : Salt) :
    (∃ L : Reading p, Shot x L) ↔ evalWithAnswerFn h (visit sk m sa a p) = Sum.inr () := by
  rw [← shot_iff trial.place,hasOffer_iff trial.bank,trial.key,trial.msg,trial.hash,
    trial.digest,trial.place]
  have eq := (off_agree h (firstHash sk m h a) (fun _ ok => firstHash_off ok)
    (visit_off sk m x.r a p)).1
  rw [eq]
  exact ⟨changeInput top hit hit sa,changeInput top hit hit x.r⟩

theorem makeShot (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (m : Message) :
    ∃ x : Paid, FirstTrial x sk m h b a p := by
  obtain ⟨x,k,e,g,r,i,j,f,l,u,bank⟩ := firstPaid m top hit
  exact ⟨x,k,e,g,r,i,j,f,l,u,bank⟩

#print axioms changeInput
#print axioms normalizedShot
#print axioms makeShot

def ShotTransfer (s : Source V) (D : Finset Query) :=
  ∀ w v, s.Fits D w → s.Fits D v → ∀ m y z,
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) →
    evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z →
    v.kept (v.place m z) →
    ∀ l : Receipt, l.At s v m (issuedKey v m z) z →
      ∀ x y : Paid, FirstTrial x v.sk m v.h s.pair l.x.a (v.place m z) →
        FirstTrial y w.sk m w.h s.pair l.x.a (v.place m z) →
        ∀ L : Reading (v.place m z), Shot x L → ∃ M : Reading (v.place m z), Shot y M

theorem transfersOfShots (tr : s.ShotTransfer D) : s.Transfers D := by
  intro w v left right m a z hw kw hv kv l pos win
  have hit := pos.picks
  have lt := left.2.2.2.1
  have rt := right.2.2.2.1
  obtain ⟨x,fx⟩ := makeShot rt hit m
  obtain ⟨y,fy⟩ := makeShot lt hit m
  obtain ⟨L,shot⟩ := (normalizedShot fx rt hit l.x.r).mpr win
  exact (normalizedShot fy lt hit l.x.r).mp
    (tr w v left right m a z hw kw hv kv l pos x y fx fy L shot)

theorem returnsOfShots (tr : s.ShotTransfer D) (fields : s.HeadAgreement D) :
    Salts (s.returns D) ∧ BytesAgree (s.returns D) :=
  ⟨saltsOfExclusion (exclusionOfTransfer (transfersOfShots tr)),bytesOfHeads fields⟩

#print axioms transfersOfShots
#print axioms returnsOfShots

theorem shots_iff_transfer : s.ShotTransfer D ↔ s.Transfers D := by
  refine ⟨transfersOfShots,?_⟩
  intro tr w v left right m a z hw kw hv kv l pos x y fx fy L shot
  have hit := pos.picks
  have win := (normalizedShot fx right.2.2.2.1 hit l.x.r).mp ⟨L,shot⟩
  exact (normalizedShot fy left.2.2.2.1 hit l.x.r).mpr
    (tr w v left right m a z hw kw hv kv l pos win)

#print axioms shots_iff_transfer
end ReturnChoice.Source

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]

theorem agreementOfShots
    (h : ∀ t, let s := returnSource rows rules hb Q t
              s.ShotTransfer D ∧ s.HeadAgreement D) :
    ReturnAgreement rows rules hb Q :=
  fun t => ReturnChoice.Source.returnsOfShots (h t).1 (h t).2

#print axioms agreementOfShots
end SignedRow

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]

theorem selectedOfShots (rep : T.Represents keys)
    (room : Room (selectedRows Q rows rules) Q (sites a Q))
    (traceOK : TraceReady rows)
    (h : ∀ t, let s := returnSource rows rules (bank a Q) Q t
              s.ShotTransfer (domain a Q) ∧ s.HeadAgreement (domain a Q)) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
          Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (selectedRows Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (selectedRows Q rows rules) Q (sites a Q))),
      PoolBounds (scanInput (returnInput rows rules (bank a Q) Q))
        rules (bank a Q) Q (sites a Q) b (trials a Q) u :=
  selectedPopulation Q rows rules rep room traceOK
    (agreementOfShots rows rules (bank a Q) Q h)

#print axioms selectedOfShots
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
