import Uniform2752NonceReachedCatalog

/-! See IssuedUnique2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size)
open Channel Channel.Live
open Uniform2752.Reader.PM
open ReaderService (TicketRow)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace ReturnChoice.Source

variable {V : Type} {s : Source V} {D : Finset Query} {rule : ReceiptRule}
    {q : TicketRow.Key} {z y : Signature size}

def IssuedAtKey (s : Source V) (D : Finset Query) (rule : ReceiptRule)
    (q : TicketRow.Key) (z : Signature size) : Prop :=
  ∃ (w : Trial Empty) m (l : Receipt), s.Reached D w m z ∧
    q = issuedKey w m z ∧ l.At s w m q z ∧ Traced l ∧ rule w m z l

theorem equalPacked {tab : TicketRow.Table}
    (a : (tab q).bind (fun row => row.pack q) = some z)
    (b : (tab q).bind (fun row => row.pack q) = some y) : z = y :=
  Option.some.inj (a.symm.trans b)

theorem issuedUniqueIff :
    (∀ q z y, s.IssuedAtKey D rule q z → s.IssuedAtKey D rule q y → z = y) ↔
    (∀ q z, s.IssuedAtKey D rule q z →
      (s.reachedTableBy D rule q).bind (fun row => row.pack q) = some z) := by
  constructor
  · intro unique k out h
    obtain ⟨w,m,l,reach,key,atL,tl,pl⟩ := h
    subst k
    obtain ⟨row,hit⟩ := reach.lookupBy (rule := rule) atL tl pl
    obtain ⟨v,n,other,r,rv,eq,atR,tr,pr,matchR⟩ := (reachedHitBy hit).2
    have same := unique (issuedKey w m out) out other
      ⟨w,m,l,reach,rfl,atL,tl,pl⟩ ⟨v,n,r,rv,eq,atR,tr,pr⟩
    exact (matchR.project atR hit).trans (congrArg some same.symm)
  · intro pack k left right hl hr
    exact equalPacked (pack k left hl) (pack k right hr)

theorem Reached.packUnique (cmp : s.ReachedComparisonsBy D rule)
    (a : s.IssuedAtKey D rule q z) :
    (s.reachedTableBy D rule q).bind (fun row => row.pack q) = some z := by
  refine (issuedUniqueIff (s := s) (D := D) (rule := rule)).mp ?_ q z a
  intro k left right hl hr
  obtain ⟨w,m,l,rw₁,eq₁,al,tl,pl⟩ := hl
  obtain ⟨v,n,r,rw₂,eq₂,ar,tr,pr⟩ := hr
  exact al.sameOutput ar fun shared =>
    (cmp w v m n left right rw₁ rw₂ k eq₁ eq₂ l r al ar tl tr pl pr shared).fields

#print axioms equalPacked
#print axioms issuedUniqueIff
#print axioms Reached.packUnique
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
