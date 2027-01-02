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

/-- The rule is fixed before selecting any catalog row. See ReaderBackedPredicate2752. -/
abbrev ReceiptRule := Trial Empty → Message → Signature size → Receipt → Prop
def anyReceipt : ReceiptRule := fun _ _ _ _ => True

def backedBy (s : Source V) (D : Finset Query) (rule : ReceiptRule) (q : TicketRow.Key) (row : TicketRow) : Prop :=
  ∃ (v : Trial Empty) n y (r : Receipt), s.Reached D v n y ∧ q = issuedKey v n y ∧
    r.At s v n q y ∧ Traced r ∧ rule v n y r ∧ r.Matches row q

def reachedTableBy (s : Source V) (D : Finset Query) (rule : ReceiptRule) : TicketRow.Table := fun q =>
  if s.catalogGuard q then
    if h : ∃ row, s.backedBy D rule q row then some h.choose else none
  else none

variable {rule : ReceiptRule}

theorem reachedHitBy {row : TicketRow} (hit : s.reachedTableBy D rule q = some row) :
    s.catalogGuard q ∧ s.backedBy D rule q row := by
  unfold reachedTableBy at hit
  split at hit
  · rename_i activeQ
    split at hit
    · rename_i h
      rw [← Option.some.inj hit]
      exact ⟨activeQ,h.choose_spec⟩
    · contradiction
  · contradiction

theorem Reached.lookupBy (a : s.Reached D w m z) (atQ : l.At s w m (issuedKey w m z) z)
    (trace : Traced l) (ok : rule w m z l) :
    ∃ row, s.reachedTableBy D rule (issuedKey w m z) = some row := by
  have h : ∃ row, s.backedBy D rule (issuedKey w m z) row :=
    ⟨l.entry,w,m,z,l,a,rfl,atQ,trace,ok,atQ.entryMatches⟩
  exact ⟨h.choose,by rw [reachedTableBy,if_pos (a.guard atQ),dif_pos h]⟩

def ReachedComparisonsBy (s : Source V) (D : Finset Query) (rule : ReceiptRule) : Prop :=
  ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
    ∀ q, q = issuedKey w m z → q = issuedKey v n y →
    ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
      Traced l → Traced r → rule w m z l → rule v n y r → l.Shared r → l.Comparisons r

theorem Reached.catalogBy (a : s.Reached D w m z)
    (produce : ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l ∧ rule w m z l)
    (compare : s.ReachedComparisonsBy D rule) :
    s.CatalogProof D w m z (s.reachedTableBy D rule) := by
  obtain ⟨l,atQ,tl,pl⟩ := produce
  obtain ⟨row,hit⟩ := a.lookupBy (rule := rule) atQ tl pl
  obtain ⟨v,n,y,r,b,eq,atR,tr,pr,c⟩ := (reachedHitBy hit).2
  exact ⟨l,atQ,tl,row,hit,.inr ⟨v,n,y,r,b.fit,b.out,b.kept,eq,atR,tr,c,
    fun x y₁ => compare w v m n z y a b _ rfl eq l r atQ atR x y₁ pl pr⟩⟩

#print axioms reachedHitBy
#print axioms Reached.lookupBy
#print axioms Reached.catalogBy

def backed (s : Source V) (D : Finset Query) (q : TicketRow.Key) (row : TicketRow) : Prop :=
  ∃ (v : Trial Empty) n y (r : Receipt), s.Reached D v n y ∧ q = issuedKey v n y ∧
    r.At s v n q y ∧ Traced r ∧ r.Matches row q

def reachedTable (s : Source V) (D : Finset Query) : TicketRow.Table :=
  s.reachedTableBy D anyReceipt

theorem reachedHit {row : TicketRow} (hit : s.reachedTable D q = some row) :
    s.catalogGuard q ∧ s.backed D q row := by
  obtain ⟨guard,v,n,y,r,b,eq,atR,tr,_,c⟩ := reachedHitBy (s := s) (D := D) (rule := anyReceipt) hit
  exact ⟨guard,v,n,y,r,b,eq,atR,tr,c⟩

theorem Reached.lookup (a : s.Reached D w m z) (atQ : l.At s w m (issuedKey w m z) z)
    (trace : Traced l) :
    ∃ row, s.reachedTable D (issuedKey w m z) = some row :=
  a.lookupBy (rule := anyReceipt) atQ trace trivial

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
  exact a.catalogBy (rule := anyReceipt) ⟨l,atQ,tl,trivial⟩
    (fun w v m n z y a b q e f l r al ar tl tr _ _ => compare w v m n z y a b q e f l r al ar tl tr)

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
variable [MemberTab (Member F T a D R) D]

section
variable (rule : ReturnChoice.Source.ReceiptRule)

def withReachedCatalogBy : DirectData (Member F T a D R) :=
  {d with catalog := fun t => (issuedSource d hb Q t).reachedTableBy D rule}

variable (t : Member F T a D R)

theorem issuedSource_unchangedBy :
    issuedSource (withReachedCatalogBy d hb Q rule) hb Q t = issuedSource d hb Q t := rfl

theorem reachedRowsBy :
    (directRows (withReachedCatalogBy d hb Q rule) hb t).signing.rows =
      (issuedSource d hb Q t).reachedTableBy D rule := rfl

theorem catalogAtMemberBy {w : Trial Empty} {m : Message} {z : Signature size}
    (reach : (issuedSource d hb Q t).Reached D w m z)
    (produce : ∃ l : ReturnChoice.Source.Receipt,
      l.At (issuedSource d hb Q t) w m (issuedKey w m z) z ∧ ReturnChoice.Source.Traced l ∧ rule w m z l)
    (compare : (issuedSource d hb Q t).ReachedComparisonsBy D rule) :
    (issuedSource (withReachedCatalogBy d hb Q rule) hb Q t).CatalogProof D w m z
      (directRows (withReachedCatalogBy d hb Q rule) hb t).signing.rows := by
  rw [issuedSource_unchangedBy,reachedRowsBy]
  exact reach.catalogBy produce compare

#print axioms issuedSource_unchangedBy
#print axioms reachedRowsBy
#print axioms catalogAtMemberBy
end

def withReachedCatalog : DirectData (Member F T a D R) :=
  withReachedCatalogBy d hb Q ReturnChoice.Source.anyReceipt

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
