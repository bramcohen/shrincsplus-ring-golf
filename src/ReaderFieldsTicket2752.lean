import ReaderFieldsAgreement2752

/-! Ticket-only payload for R9aFields2752. No run witness enters the table. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Opp render)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure TicketRow where
  profile : Fin 4
  saved : ∀ i, Reads.savedSlot i → ℕ
  left : ℕ
  right : ℕ
  bank : Fin 21 → ℕ
  nonce : Fin 4 → ℕ
  ring : ℕ
  root : ℕ
  leaf : Fin 4 → ℕ
  siblings : Opp

namespace TicketRow
abbrev Key := Salt × _root_.Alias29.Digest.Answer
abbrev Table := Key → Option TicketRow

def reads (r : TicketRow) (q : Key) : Reads :=
  ⟨q.1.val,fun i => if h : Reads.savedSlot i then r.saved i h else 0,
    r.left,r.right,r.bank,r.nonce,r.ring,r.root,r.leaf⟩

def pack (r : TicketRow) (q : Key) :=
  render r.profile (r.reads q).array r.siblings

def panel {K : Type} (rows : Table) (base : Panel sub.sizes K) : Panel sub.sizes K :=
  { base with payload := fun _ _ _ ticket =>
      ticket.bind fun q => (rows q).bind fun r => r.pack q }

theorem present {K : Type} {rows : Table} {r : TicketRow} {q : Key}
    (hit : rows q = some r) (base : Panel sub.sizes K) :
    ∀ es m v, (panel rows base).payload es m v (some q) = r.pack q := by
  intro es m v
  change (rows q).bind (fun s => s.pack q) = _
  rw [hit]
  rfl

structure Sources (r : TicketRow) (q : Key) (k : Fin 4) (v : Reads) (o : Opp) : Prop where
  profile : r.profile = k
  salt : q.1.val = v.salt
  left : r.left = v.left
  right : r.right = v.right
  bank : ∀ j, r.bank j = v.bank j
  nonce : ∀ j, r.nonce j = v.nonce j
  ring : r.ring = v.ring
  root : r.root = v.root
  leaf : ∀ j, r.leaf j = v.leaf j
  siblings : ∀ j, r.siblings.val j = o.val j

theorem Sources.result {r : TicketRow} {q : Key} {k : Fin 4} {v : Reads} {o : Opp}
    (h : Sources r q k v o) (saved : ∀ i hi, r.saved i hi = v.saved i)
    {z : Bytes 2752} (ok : render k v.array o = some z) : r.pack q = some z := by
  have agree : (r.reads q).Agree v := by
    refine ⟨h.salt,?_,h.left,h.right,h.bank,h.nonce,h.ring,h.root,h.leaf⟩
    intro i hi
    change (if p : Reads.savedSlot i then r.saved i p else 0) = _
    rw [dif_pos hi]
    exact saved i hi
  unfold pack
  rw [h.profile]
  exact (agree.packed h.siblings k ok).trans ok

#print axioms present
#print axioms Sources.result
end TicketRow
end
end Uniform2754.Compiler.Tape.ReaderService
