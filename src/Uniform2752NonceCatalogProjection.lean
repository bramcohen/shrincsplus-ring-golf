import Uniform2752NonceProduced

/-! Project a fixed catalog entry onto a retained issued receipt.
See ReaderCatalogProjection2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Uniform2754.Compiler
open CappedWriter (Trial size)
open ReaderService (TicketRow)
open TicketRow (Key)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace ReturnChoice.Source
variable {V : Type} {s : Source V} {w v : Trial Empty}
    {m n : Message} {q : Key} {z y : Signature size} {l r : Receipt}
    {tab : TicketRow.Table} {row : TicketRow}

structure Receipt.Matches (l : Receipt) (row : TicketRow) (q : Key) : Prop where
  profile : row.profile = profileIndex l.r.a
  reads : (row.reads q).Agree l.r.reads
  siblings : ∀ j, row.siblings.val j = l.r.o.val j

theorem Receipt.Matches.project (c : l.Matches row q) (a : l.At s w m q z)
    (hit : tab q = some row) :
    (tab q).bind (fun t => t.pack q) = some z := by
  rw [hit]
  change row.pack q = some z
  unfold TicketRow.pack
  rw [c.profile]
  exact (c.reads.packed c.siblings (profileIndex l.r.a) a.bytes).trans a.bytes

theorem Receipt.At.project (a : l.At s w m q z) (hit : tab q = some row)
    (src : row.Sources q (profileIndex l.r.a) l.r.reads l.r.o)
    (saved : ∀ i hi, row.saved i hi = l.r.reads.saved i) :
    (tab q).bind (fun t => t.pack q) = some z := by
  rw [hit]
  exact src.result saved a.bytes

theorem Receipt.At.projectIssued (a : l.At s w m (issuedKey w m z) z)
    (hit : tab (issuedKey w m z) = some row)
    (profile : row.profile = profileIndex l.r.a)
    (saved : ∀ i hi, row.saved i hi = l.r.reads.saved i)
    (left : row.left = l.r.reads.left) (right : row.right = l.r.reads.right)
    (bank : ∀ j, row.bank j = l.r.reads.bank j)
    (nonce : ∀ j, row.nonce j = l.r.reads.nonce j)
    (ring : row.ring = l.r.reads.ring) (root : row.root = l.r.reads.root)
    (leaf : ∀ j, row.leaf j = l.r.reads.leaf j)
    (siblings : ∀ j, row.siblings.val j = l.r.o.val j) :
    (tab (issuedKey w m z)).bind (fun t => t.pack (issuedKey w m z)) = some z := by
  refine a.project hit ⟨profile,?_,left,right,bank,nonce,ring,root,leaf,siblings⟩ saved
  change (issuedKey w m z).1.val = (SignerLog.CapIssue.salt l.x.entry l.x.h l.x.n).val
  rw [l.x.salt_eq,a.salt]

theorem Receipt.At.projectCompared (a : l.At s w m q z) (b : r.At s v n q y)
    (compare : l.Shared r → l.Comparisons r)
    (hit : tab q = some row) (c : r.Matches row q) :
    (tab q).bind (fun t => t.pack q) = some z := by
  have eq := a.sameOutput b (fun shared => (compare shared).fields)
  exact (c.project b hit).trans (congrArg some eq.symm)

#print axioms Receipt.Matches.project
#print axioms Receipt.At.project
#print axioms Receipt.At.projectIssued
#print axioms Receipt.At.projectCompared
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
