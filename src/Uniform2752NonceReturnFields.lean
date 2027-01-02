import Uniform2752NonceReturnReceipt

/-! Identify accepted packet, place, profile, salt and root from one issued ticket. See NonceCount2752.md. -/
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

variable {l r : Receipt} {n : Message} {q : Key} {y : Signature size}

structure Receipt.Shared (l r : Receipt) : Prop where
  salt : l.x.r = r.x.r
  word : l.x.a = r.x.a
  roots : l.x.roots = r.x.roots
  accepted : l.r.a = r.r.a
  place : l.x.p = r.x.p
  profile : profileIndex l.r.a = profileIndex r.r.a
  across : l.x.across = r.x.across

theorem Receipt.At.sharedAcross {t : Source V} (a : l.At s w m q z) (b : r.At t v n q y)
    (pair : s.pair = t.pair) : l.Shared r := by
  have word : l.x.a = r.x.a := by
    apply BitVec.eq_of_toNat_eq
    exact congrArg Fin.val (a.word.trans b.word.symm)
  have accepted : l.r.a = r.r.a :=
    Subtype.ext (l.r.digest.symm.trans (word.trans r.r.digest))
  have pos : l.x.p = r.x.p := by rw [← l.r.place,← r.r.place,accepted]
  have roots := a.roots.trans (pair.trans b.roots.symm)
  refine ⟨a.salt.trans b.salt.symm,word,roots,accepted,pos,congrArg profileIndex accepted,?_⟩
  rw [Paid.across,Paid.across,pos,roots]

theorem Receipt.At.shared (a : l.At s w m q z) (b : r.At s v n q y) : l.Shared r :=
  a.sharedAcross b rfl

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

#print axioms Receipt.At.sharedAcross
#print axioms Receipt.At.shared
#print axioms Receipt.Shared.reads
#print axioms Receipt.Shared.sameBytes
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
