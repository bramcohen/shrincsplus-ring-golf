import ReaderActiveWriter2752
import SignLogRecordedReceipt2752

/-! See SignLogRecordedPhysical2752.md. -/
noncomputable section
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Verifier.Reference.Selected (Producer)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Tail)
open _root_.Alias29.U2752.Signer.Scan.PathWire (observed)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived packetKey)
open _root_.Alias29.U2752.SignerLog.CapIssue.Recorded
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Signer.IssueWire (wire)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.LogCap (Active tailEntry answer saltAt)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Uniform2752.Digest (Place)
open Uniform2752.PhysSelect (excluded)
open Uniform2752.GiveUp.Phys (selectPhys)
open Short2755.Primary.RootGame.Alias29.Event (Literals)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (StepsAt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab msg chosen opening)
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index msg

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {buf : Bytes 2752} {i : Nat} {d : Decoded h m}
    {P : Point} {xs : List Answer} {y : Answer} {S : StepsAt P xs y}
    {D : Dig} {r : Starts} {H : DigTab}

def OfferLiterals (sk : SecretKey) (roots : Node × Node) (d : Decoded h m)
    (S : StepsAt P xs y) : Prop :=
  ∀ s u row (f : Offer s u (profileIndex d.digest) row h (saltOf d)),
    Arrived (tailEntry sk m) h u →
    Producer (a := d.digest) f (packetKey h roots) →
    ∀ path, Tail (profileIndex d.digest) row (observed (profileIndex d.digest) row s) u path →
      Literals S d.fields (f.ok.head.attach path)

theorem physicalOfOffer (hi : i < 2^25) (hit : AtOffer sk m h roots buf i)
    (eq : saltAt (tailEntry sk m) h i = saltOf d)
    (cmp : OfferLiterals sk roots d S) : Physical sk d S (some buf) := by
  obtain ⟨a,s,u,row,f,_,reply,arr,prod,_⟩ := hit
  have loaded : Uniform2752.Loop.Loaded (tailEntry sk m) m :=
    (_root_.Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl layout_ok size_lt_limit).message
  have idx := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) h
    (2^25 - 1 - i) (by omega)
  rw [show 2^25 - (2^25 - 1 - i + 1) = i by omega] at idx
  have query : msg (saltAt (tailEntry sk m) h i) m =
      _root_.Alias29.Contest.SaltWire.index (tailEntry sk m) h i := idx
  rw [eq] at query
  have same : a = d.digest := by
    apply Subtype.ext
    refine reply.symm.trans ?_
    unfold answer
    rw [← query]
    exact d.reply
  subst a
  have reached : ∃ g : Offer s u (profileIndex d.digest) row h (saltOf d),
      Producer (a := d.digest) g (packetKey h roots) := by
    rw [← eq]
    exact ⟨f,prod⟩
  obtain ⟨g,back⟩ := reached
  exact ⟨rfl,s,u,row,arr,g,cmp s u row g arr back⟩

theorem physicalOfSalt (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (eq : wire.salt buf = saltOf d)
    (cmp : ∀ roots, evalWithAnswerFn h (root scanFull sk) = some roots →
      OfferLiterals sk roots d S) : Physical sk d S (some buf) := by
  obtain ⟨roots,i,_,_,_,_,top,live,_,_,_,_,hit,stamp,_⟩ := receiptOfResult out
  have hi : i < 2^25 := by
    have := live.2
    omega
  exact physicalOfOffer hi hit (stamp.symm.trans eq) (cmp roots top)

def InstalledPrefix (sk : SecretKey) (m : Message) (h : Hash)
    (D : Dig) (r : Starts) (H : DigTab) : Prop :=
  let z := tailEntry sk m
  ∀ roots, evalWithAnswerFn h (root scanFull sk) = some roots →
    ∀ i j fs p, Active i j → Trace z h (mark roots) (visit sk m) i j fs →
      selectPhys (mark roots) fs (answer z h i) = some p →
      evalWithAnswerFn h (visit sk m (saltAt z h i) (answer z h i) p) = Sum.inr () →
      ∃ K : Place → Bool, K p = true ∧
        ((∀ q, K q = true → ¬ excluded fs q) ∨ LocalSuccess sk m z h (mark roots) i K) ∧
        Agrees z h (mark roots) m i K D r H

theorem physicalOfResult (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (atD : chosen D r H m = some (saltOf d)) (installed : InstalledPrefix sk m h D r H)
    (cmp : ∀ roots, evalWithAnswerFn h (root scanFull sk) = some roots →
      OfferLiterals sk roots d S) : Physical sk d S (some buf) := by
  obtain ⟨roots,i,j,fs,p,_,top,live,tr,_,sel,yes,hit,_,_,lookup⟩ := receiptOfResult out
  obtain ⟨K,on,safe,cells⟩ := installed roots top i j fs p live tr sel yes
  have op := lookup K D r H on safe cells
  have eq : saltAt (tailEntry sk m) h i = saltOf d := by
    rw [opening,atD,Option.bind_some] at op
    cases slot : H (saltOf d,m) with
    | none => rw [slot] at op; cases op
    | some a =>
      rw [slot,Option.map_some] at op
      exact congrArg Prod.fst (Option.some.inj op.symm)
  have hi : i < 2^25 := by
    have := live.2
    omega
  exact physicalOfOffer hi hit eq (cmp roots top)
#print axioms OfferLiterals
#print axioms InstalledPrefix

#print axioms physicalOfOffer
#print axioms physicalOfSalt
#print axioms physicalOfResult
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
end
