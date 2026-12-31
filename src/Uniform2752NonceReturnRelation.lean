import Uniform2752NonceReturnPack
import ReaderPhysicalSuccess2752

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
open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReturnChoice
variable {V : Type} {D : Finset Query}

structure Source (V : Type) where
  menu : Menu V
  seed : Loc → BitVec 256
  hash : Hash
  raw : RawTable
  salt : Message → BitVec 256
  pair : Node × Node

namespace Source
variable (s : Source V)

def Fits (D : Finset Query) (w : Trial Empty) :=
  w.P = point2752 ∧ w.kept = s.menu.active ∧
  TopReplay.CoeffAt w.sk s.raw w.h ∧
  evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair ∧
  (∀ m, saltQuery w.sk m ∈ D) ∧ (∀ r m, msg r m ∈ D) ∧
  ∃ (g : ReaderGateP size Empty V) (r : Signing),
    Attached (r.menu s.menu s.hash) s.seed s.hash w.sk g ∧
    SaltAt w.sk s.salt g ∧ Keeps g D w.h

def returns (D : Finset Query) : Relation := fun m q z =>
  ∃ w : Trial Empty, s.Fits D w ∧ evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
    w.kept (w.place m z) ∧ q = issuedKey w m z

theorem packable (D : Finset Query) : Packable (s.returns D) := by
  rintro m q z ⟨w,h,out,_,rfl⟩
  exact issuedPack w h.2.2.2.1 out

theorem fitted {Ω : Type} {N : ℕ} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {r : Signing}
    (x : r.Match s.menu s.hash w B ω i j s.seed)
    (point : w.P = point2752) (salts : r.salt = s.salt)
    (coeff : TopReplay.CoeffAt w.sk s.raw w.h)
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair) : s.Fits D w := by
  refine ⟨point,x.active,coeff,top,?_,x.msgMem,B.gate ω i j,r,?_,?_,drawKeeps x.grid⟩
  · rw [x.grid.seed]
    exact x.saltMem
  · rw [x.grid.seed]
    exact x.row
  · rw [x.grid.seed,← salts]
    exact x.saltAt

def install (D : Finset Query) (r : Signing) : Signing :=
  {r with selector := some (ReturnChoice.salt (s.returns D)), rows := ReturnChoice.rows (s.returns D)}

theorem prior {w : Trial Empty} (fit : s.Fits D w)
    (salts : Salts (s.returns D)) (bytes : BytesAgree (s.returns D))
    (r : Signing) (u : ℕ) : (s.install D r).PriorNode w u := by
  change (s.install D r).SelectedAt (ReturnChoice.salt (s.returns D)) w u
  intro m k es rel _ z out kept
  exact record (s.returns D) ⟨salts,bytes,s.packable D⟩ m (issuedKey w m z) z
    ⟨w,fit,out,kept,rfl⟩

#print axioms packable
#print axioms fitted
#print axioms prior
end Source
end ReturnChoice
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

theorem sameSalt (a : s.Fits D w) (b : s.Fits D v) (m : Message) (i : ℕ) :
    saltAt (tailEntry w.sk m) w.h i = saltAt (tailEntry v.sk m) v.h i := by
  obtain ⟨_,_,_,_,cover,_,_,_,attach,salt,keep⟩ := a
  obtain ⟨_,_,_,_,cover',_,_,_,attach',salt',keep'⟩ := b
  have e := (starts_eq s.salt salt attach.key_eq keep cover m).symm.trans
    (starts_eq s.salt salt' attach'.key_eq keep' cover' m)
  unfold saltAt
  rw [e]

theorem queryAt (w : Trial Empty) (m : Message) {i : ℕ} (hi : i < 2^25) :
    msg (saltAt (tailEntry w.sk m) w.h i) m = index (tailEntry w.sk m) w.h i := by
  have loaded : Uniform2752.Loop.Loaded (tailEntry w.sk m) m :=
    (_root_.Alias29.Images.StartupGuard.initial_inputs sub w.sk m rfl rfl
      SignerLog.layout_ok SignerLog.size_lt_limit).message
  have eq := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) w.h
    (2^25 - 1 - i) (by omega)
  rw [show 2^25 - (2^25 - 1 - i + 1) = i by omega] at eq
  exact eq

theorem pickAt (a : s.Fits D w) (m : Message) {i : ℕ} (hi : i < 2^25) :
    picked w m s.pair i = Uniform2752.Digest.pick (mark s.pair)
      (s.hash (msg (saltAt (tailEntry w.sk m) w.h i) m)) := by
  obtain ⟨_,_,_,_,_,messages,_,_,attach,_,keep⟩ := a
  let r := saltAt (tailEntry w.sk m) w.h i
  unfold picked answer
  rw [← queryAt w m hi,message_eq attach keep _ (messages r m) (msg_low m r)]

theorem samePick (a : s.Fits D w) (b : s.Fits D v) (m : Message) {i : ℕ} (hi : i < 2^25) :
    picked w m s.pair i = picked v m s.pair i := by
  rw [pickAt a m hi,pickAt b m hi,sameSalt a b m i]

theorem winnerOf (a : s.Fits D w) (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    Winner w m s.pair z :=
  issuedWinner w (by rw [a.1] <;> rfl) (by rw [a.1] <;> rfl) a.2.2.2.1 out

#print axioms sameSalt
#print axioms queryAt
#print axioms pickAt
#print axioms samePick
#print axioms winnerOf

def Exclusion (s : Source V) (D : Finset Query) :=
  ∀ w v, s.Fits D w → s.Fits D v → ∀ m y z,
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) →
    evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z →
    v.kept (v.place m z) → ¬ Blocked w m s.pair (v.place m z)

theorem saltsOfExclusion (ex : s.Exclusion D) : Salts (s.returns D) := by
  rintro m q y r z ⟨w,a,left,ka,rfl⟩ ⟨v,b,right,kb,rfl⟩
  obtain ⟨i,hi,si,pi,ei,_⟩ := winnerOf a left
  obtain ⟨j,hj,sj,pj,ej,_⟩ := winnerOf b right
  have ij : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (ex v w b a m z y right kb left ka
        (ej i lt _ ((samePick b a m hi).trans pi))).elim
    · exact eq
    exact (ex w v a b m y z left ka right kb
      (ei j gt _ ((samePick a b m hj).trans pj))).elim
  subst j
  exact si.trans ((sameSalt a b m i).trans sj.symm)

#print axioms saltsOfExclusion

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer Front Launch Held Retained KeptHead)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)

structure Receipt where
  x : Paid
  d : MachineState
  mid : MachineState
  u : MachineState
  z₀ : MachineState
  a : MachineState
  b : MachineState
  v : MachineState
  i : MachineState
  right : MachineState
  y : ℕ
  r : Retained x d mid z₀ v i
  reached : Arrived x.entry x.h x.t
  offer : ReturnedOffer x v i
  head : KeptHead r
  front : Front x d mid y u z₀ a b
  launch : Launch x d mid
  held : Held a b v right

structure Receipt.At (l : Receipt) (s : Source V) (w : Trial Empty)
    (m : Message) (q : Key) (z : Signature size) : Prop where
  sk : l.x.sk = w.sk
  hash : l.x.h = w.h
  message : l.x.m = m
  roots : l.x.roots = s.pair
  place : l.x.p = w.place m z
  salt : l.x.r = q.1
  word : l.x.a.toFin = q.2
  bytes : l.r.payload = some z

theorem receiptOf (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z := by
  obtain ⟨j,hj,salt,_,_,x,v,i,sk,h,em,roots,idx,pos,here,offer⟩ := winnerOf fit out
  obtain ⟨d,g,u,z₀,a,b,right,y,r,head,front,launch,held⟩ := offer.keptHead
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  have path : Arrived x.entry x.h T := by
    unfold Paid.entry
    rw [sk,h,em]
    exact run
  have bytes := head.buffer front launch held x.rootWords path halt (here.trans offer.arrived)
  let l : Receipt := ⟨x,d,g,u,z₀,a,b,v,i,right,y,r,here,offer,head,front,launch,held⟩
  refine ⟨l,sk,h,em,roots,pos,?_,?_,bytes.trans (congrArg some buf)⟩
  · change x.r = Signer.IssueWire.wire.salt z
    rw [Paid.r,Paid.entry,sk,h,em,idx,salt]
  · change x.a.toFin = (w.h (msg (Signer.IssueWire.wire.salt z) m)).toFin
    rw [Paid.a,Paid.entry,sk,h,em,idx,salt,queryAt w m hj] <;> rfl

#print axioms receiptOf

section
variable {l r : Receipt} {n : Message} {q : Key} {y : Signature size}

structure Receipt.Shared (l r : Receipt) : Prop where
  salt : l.x.r = r.x.r
  word : l.x.a = r.x.a
  roots : l.x.roots = r.x.roots
  accepted : l.r.a = r.r.a
  place : l.x.p = r.x.p
  profile : profileIndex l.r.a = profileIndex r.r.a
  across : l.x.across = r.x.across

theorem Receipt.At.shared (a : l.At s w m q z) (b : r.At s v n q y) :
    l.Shared r := by
  have word : l.x.a = r.x.a := by
    apply BitVec.eq_of_toNat_eq
    exact congrArg Fin.val (a.word.trans b.word.symm)
  have accepted : l.r.a = r.r.a :=
    Subtype.ext (l.r.digest.symm.trans (word.trans r.r.digest))
  have pos : l.x.p = r.x.p := by rw [← l.r.place,← r.r.place,accepted]
  have roots := a.roots.trans b.roots.symm
  refine ⟨a.salt.trans b.salt.symm,word,roots,accepted,pos,congrArg profileIndex accepted,?_⟩
  rw [Paid.across,Paid.across,pos,roots]

structure Receipt.Fields (l r : Receipt) : Prop where
  saved : ∀ i, Reads.savedSlot i → l.r.reads.saved i = r.r.reads.saved i
  left : l.r.reads.left = r.r.reads.left
  right : l.r.reads.right = r.r.reads.right
  bank : ∀ j, l.r.reads.bank j = r.r.reads.bank j
  nonce : ∀ j, l.r.reads.nonce j = r.r.reads.nonce j
  ring : l.r.reads.ring = r.r.reads.ring
  leaf : ∀ j, l.r.reads.leaf j = r.r.reads.leaf j
  siblings : ∀ j, l.r.o.val j = r.r.o.val j

theorem Receipt.Shared.reads (a : l.Shared r) (f : l.Fields r) :
    l.r.reads.Agree r.r.reads := by
  refine ⟨?_,f.saved,f.left,f.right,f.bank,f.nonce,f.ring,?_,f.leaf⟩
  · change (SignerLog.CapIssue.salt l.x.entry l.x.h l.x.n).val =
      (SignerLog.CapIssue.salt r.x.entry r.x.h r.x.n).val
    rw [l.x.salt_eq,r.x.salt_eq,a.salt]
  · change Top.quotient l.x.across = Top.quotient r.x.across
    rw [a.across]

theorem Receipt.Shared.sameBytes (a : l.Shared r) (f : l.Fields r)
    (left : l.r.payload = some z) (right : r.r.payload = some y) : z = y := by
  have eq := (a.reads f).packed f.siblings (profileIndex r.r.a) right
  apply Option.some.inj
  refine left.symm.trans (Eq.trans ?_ right)
  unfold Retained.payload
  rw [a.profile]
  exact eq

#print axioms Receipt.At.shared
#print axioms Receipt.Shared.reads
#print axioms Receipt.Shared.sameBytes

theorem Receipt.At.sameOutput (a : l.At s w m q z) (b : r.At s v n q y)
    (fields : l.Shared r → l.Fields r) : z = y :=
  let common := a.shared b
  common.sameBytes (fields common) a.bytes b.bytes

#print axioms Receipt.At.sameOutput
end
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
