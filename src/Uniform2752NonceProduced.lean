import Uniform2752NonceIssuedService
import R9aPaymentTag2752

/-! Compare two reached, traced receipts. See NonceLowerReceipt2752 and NonceHeadAssembly2752. -/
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

open ReaderService (TicketRow)
open TicketRow (Key)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Search input)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V}

def Traced (l : Receipt) : Prop :=
  ∀ k : _root_.Alias29.U2752.Signer.Scan.Attached.Layer, ∃ u s,
    Search l.x l.d l.mid k (input l.x k) u s
      (l.r.pr.first (_root_.Alias29.U2752.Signer.Scan.Attached.lower k)) ∧
    (l.r.pr.first (_root_.Alias29.U2752.Signer.Scan.Attached.lower k)).getReg .x10 = 1

def Produces (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w : Trial Empty), s.Fits D w → ∀ m z,
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
    w.kept (w.place m z) → ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l

def PaidProducedAgreement (s : Source V) (D : Finset Query) :=
  ∀ (w v : Trial Empty), s.Fits D w → s.Fits D v →
    ∀ m n z y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) → evalWithAnswerFn v.h (programs .sign (v.sk,n)) = some y →
      v.kept (v.place n y) → ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
        Traced l → Traced r → l.Shared r → l.Fields r

structure Receipt.Comparisons (l r : Receipt) : Prop where
  first : l.r.reads.saved 1 = r.r.reads.saved 1
  low : ∀ j, 4 ≤ j → j < 48 → l.r.reads.saved j = r.r.reads.saved j
  upper₀ : ∀ j, 69 ≤ j → j < 91 → l.r.reads.saved j = r.r.reads.saved j
  upper₁ : ∀ j, 91 ≤ j → j < 112 → l.r.reads.saved j = r.r.reads.saved j
  upper₂ : ∀ j, 112 ≤ j → j < 134 → l.r.reads.saved j = r.r.reads.saved j
  left : l.r.reads.left = r.r.reads.left
  right : l.r.reads.right = r.r.reads.right
  bank : ∀ j, l.r.reads.bank j = r.r.reads.bank j
  ring : l.r.reads.ring = r.r.reads.ring
  layer : ∀ j, l.r.reads.nonce j = r.r.reads.nonce j ∧ l.r.reads.leaf j = r.r.reads.leaf j
  siblings : ∀ j, l.r.o.val j = r.r.o.val j

theorem Receipt.Comparisons.fields {l r : Receipt} (c : l.Comparisons r) : l.Fields r := by
  refine ⟨?_,c.left,c.right,c.bank,fun j => (c.layer j).1,c.ring,fun j => (c.layer j).2,c.siblings⟩
  intro j hj
  rcases hj with h|h|h|h|h
  · subst j
    exact c.first
  · exact c.low j h.1 h.2
  · exact c.upper₀ j h.1 h.2
  · exact c.upper₁ j h.1 h.2
  · exact c.upper₂ j h.1 h.2

theorem producedAgreement
    (compare : ∀ (w v : Trial Empty), s.Fits D w → s.Fits D v →
      ∀ m n z y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
        w.kept (w.place m z) → evalWithAnswerFn v.h (programs .sign (v.sk,n)) = some y →
        v.kept (v.place n y) → ∀ q, q = issuedKey w m z → q = issuedKey v n y →
        ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
          Traced l → Traced r → l.Shared r → l.Comparisons r) :
    s.PaidProducedAgreement D :=
  fun w v a b m n z y left k right h q eq other l r al br tl tr shared =>
    (compare w v a b m n z y left k right h q eq other l r al br tl tr shared).fields

theorem bytesOfProduced (produce : s.Produces D) (ok : s.PaidProducedAgreement D) :
    BytesAgree (s.returns D) := by
  rintro m n q z y ⟨w,a,left,k,eq⟩ ⟨v,b,right,h,other⟩
  obtain ⟨l,al,tl⟩ := produce w a m z left k
  obtain ⟨r,br,tr⟩ := produce v b n y right h
  rw [← eq] at al
  rw [← other] at br
  exact al.sameOutput br (ok w v a b m n z y left k right h q eq other l r al br tl tr)

#print axioms Receipt.Comparisons.fields
#print axioms producedAgreement
#print axioms bytesOfProduced
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
