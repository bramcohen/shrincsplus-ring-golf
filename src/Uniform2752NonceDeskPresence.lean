import Uniform2752NonceReachedCatalog
import Uniform2752NonceDeskForced

/-! NonceDeskPresence2752. -/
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

open ReaderService (Lookup)
open ReaderService.VisibleDesk (UniqueAt)

structure ReceiptQuery (V : Type) where
  src : Source V
  domain : Finset Query
  policy : ReceiptRule
  installed : Lookup

namespace ReceiptQuery
variable {V : Type} (x : ReceiptQuery V)
abbrev table := x.src.reachedTableBy x.domain x.policy

def output : Option (Signature size) :=
  x.installed.bind fun q => (x.table q).bind fun row => row.pack q

def Candidate (z : Signature size) : Prop :=
  ∃ q (v : Trial Empty) n (r : Receipt), x.installed = some q ∧
    x.src.Reached x.domain v n z ∧ q = issuedKey v n z ∧
    r.At x.src v n q z ∧ Traced r ∧ x.policy v n z r

theorem selected {q : Key} {row : TicketRow}
    (op : x.installed = some q) (hit : x.table q = some row) :
    ∃ z, x.output = some z ∧ x.Candidate z := by
  obtain ⟨v,n,y,r,a,eq,atR,tr,pr,c⟩ :=
    (reachedHitBy (s := x.src) (D := x.domain) (rule := x.policy) hit).2
  refine ⟨y,?_,q,v,n,r,op,a,eq,atR,tr,pr⟩
  rw [output,op]
  exact c.project (tab := x.table) atR hit

theorem actual {z : Signature size} (h : x.output = some z) : x.Candidate z := by
  cases op : x.installed with
  | none => simp [output,op] at h
  | some q =>
    cases hit : x.table q with
    | none => simp [output,op,hit] at h
    | some row =>
      obtain ⟨y,hy,cy⟩ := x.selected op hit
      exact Option.some.inj (hy.symm.trans h) ▸ cy

theorem present_iff :
    (∃ z, x.output = some z) ↔ ∃ z, x.Candidate z := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,x.actual h⟩
  · rintro ⟨z,q,v,n,r,op,a,rfl,atR,tr,pr⟩
    obtain ⟨row,hit⟩ := a.lookupBy (rule := x.policy) atR tr pr
    obtain ⟨y,hy,_⟩ := x.selected op hit
    exact ⟨y,hy⟩

theorem absent_iff : x.output = none ↔ ¬ ∃ z, x.Candidate z := by
  rw [← x.present_iff]
  cases x.output <;> simp

theorem actual_iff (unique : UniqueAt x.Candidate) (z : Signature size) :
    x.output = some z ↔ x.Candidate z := by
  refine ⟨x.actual,fun cz => ?_⟩
  obtain ⟨y,hy⟩ := x.present_iff.mpr ⟨z,cz⟩
  exact hy.trans (congrArg some (unique y z (x.actual hy) cz))

#print axioms selected
#print axioms actual
#print axioms present_iff
#print axioms absent_iff
#print axioms actual_iff
end ReceiptQuery
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
