import Uniform2752NonceIssuedInputs

/-! A catalog fixed by the ordinary source, with a reached witness for every hit.
See ReaderReachedCatalog2752. -/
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

open Uniform2752.Digest.Payment (held)
open ReaderService (TicketRow)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.Digest (pick)

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {w : Trial Empty}
    {m : Message} {z : Signature size} {q : TicketRow.Key} {l : Receipt}

structure Reached (s : Source V) (D : Finset Query) (w : Trial Empty)
    (m : Message) (z : Signature size) : Prop where
  fit : s.Fits D w
  node : ∃ n k es rel, w.Agree n ∧ w.Active n ∧
    Run w.p w.tree w.x n = ((Raw.sign m k,es),rel)
  out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z
  kept : w.kept (w.place m z)

def catalogGuard (s : Source V) (q : TicketRow.Key) : Prop :=
  ∃ p, pick (mark s.pair) (BitVec.ofFin q.2) = some p ∧ s.menu.active p

theorem Reached.guard (a : s.Reached D w m z) (atQ : l.At s w m q z) :
    s.catalogGuard q := by
  refine ⟨l.x.p,?_,?_⟩
  · rw [← atQ.word,← atQ.roots]
    exact (selectPhys_some l.x.selected).1
  · rw [atQ.place,← a.fit.2.1]
    exact a.kept

def Receipt.entry (l : Receipt) : TicketRow :=
  let v := l.r.reads
  ⟨profileIndex l.r.a,fun i _ => v.saved i,v.left,v.right,v.bank,v.nonce,
    v.ring,v.root,v.leaf,l.r.o⟩

theorem Receipt.At.entryMatches (a : l.At s w m q z) : l.Matches l.entry q := by
  refine ⟨rfl,⟨?_,?_,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ => rfl⟩,fun _ => rfl⟩
  · change q.1.val = (SignerLog.CapIssue.salt l.x.entry l.x.h l.x.n).val
    rw [l.x.salt_eq,a.salt]
  · intro i hi
    change (if h : _root_.Alias29.U2752.Signer.Scan.OwnerFinish.Reads.savedSlot i
      then l.entry.saved i h else 0) = _
    rw [dif_pos hi] <;> rfl

def backed (s : Source V) (D : Finset Query) (q : TicketRow.Key) (row : TicketRow) : Prop :=
  ∃ (v : Trial Empty) n y (r : Receipt), s.Reached D v n y ∧ q = issuedKey v n y ∧
    r.At s v n q y ∧ Traced r ∧ r.Matches row q

def reachedTable (s : Source V) (D : Finset Query) : TicketRow.Table := fun q =>
  if s.catalogGuard q then
    if h : ∃ row, s.backed D q row then some h.choose else none
  else none

theorem reachedHit {row : TicketRow} (hit : s.reachedTable D q = some row) :
    s.catalogGuard q ∧ s.backed D q row := by
  unfold reachedTable at hit
  split at hit
  · rename_i activeQ
    split at hit
    · rename_i h
      rw [← Option.some.inj hit]
      exact ⟨activeQ,h.choose_spec⟩
    · contradiction
  · contradiction

theorem Reached.lookup (a : s.Reached D w m z) (atQ : l.At s w m (issuedKey w m z) z)
    (trace : Traced l) :
    ∃ row, s.reachedTable D (issuedKey w m z) = some row := by
  have h : ∃ row, s.backed D (issuedKey w m z) row :=
    ⟨l.entry,w,m,z,l,a,rfl,atQ,trace,atQ.entryMatches⟩
  exact ⟨h.choose,by rw [reachedTable,if_pos (a.guard atQ),dif_pos h]⟩

def ReachedComparisons (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      Traced l → Traced r → l.Shared r → l.Comparisons r

theorem Reached.catalog (a : s.Reached D w m z)
    (produce : ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l)
    (compare : s.ReachedComparisons D) :
    s.CatalogProof D w m z (s.reachedTable D) := by
  obtain ⟨l,atQ,tl⟩ := produce
  obtain ⟨row,hit⟩ := a.lookup atQ tl
  obtain ⟨v,n,y,r,b,eq,atR,tr,c⟩ := (reachedHit hit).2
  exact ⟨l,atQ,tl,row,hit,.inr ⟨v,n,y,r,b.fit,b.out,b.kept,eq,atR,tr,c,
    compare w v m n z y a b _ rfl eq l r atQ atR⟩⟩

#print axioms Reached.guard
#print axioms Receipt.At.entryMatches
#print axioms reachedHit
#print axioms Reached.lookup
#print axioms Reached.catalog
end ReturnChoice.Source

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)

def withReachedCatalog : DirectData (Member F T a D R) :=
  {d with catalog := fun t => (issuedSource d hb Q t).reachedTable D}

variable (t : Member F T a D R)

theorem issuedSource_unchanged :
    issuedSource (withReachedCatalog d hb Q) hb Q t = issuedSource d hb Q t := rfl

theorem reachedRows :
    (directRows (withReachedCatalog d hb Q) hb t).signing.rows =
      (issuedSource d hb Q t).reachedTable D := rfl

theorem catalogAtMember {w : Trial Empty} {m : Message} {z : Signature size}
    (reach : (issuedSource d hb Q t).Reached D w m z)
    (produce : ∃ l : ReturnChoice.Source.Receipt,
      l.At (issuedSource d hb Q t) w m (issuedKey w m z) z ∧ ReturnChoice.Source.Traced l)
    (compare : (issuedSource d hb Q t).ReachedComparisons D) :
    (issuedSource (withReachedCatalog d hb Q) hb Q t).CatalogProof D w m z
      (directRows (withReachedCatalog d hb Q) hb t).signing.rows := by
  rw [issuedSource_unchanged,reachedRows]
  exact reach.catalog produce compare

#print axioms issuedSource_unchanged
#print axioms reachedRows
#print axioms catalogAtMember
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
