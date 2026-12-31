import Uniform2752NoncePrefix
import ReaderInstalledOutput2752

/-! Prior issues before the mark. See NonceEarlierIssue2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
structure EarlierIssue {v : Trial Empty} {p : P} {D : Finset Query} {C : Type}
    (a : VisitWitness v D C p) (t : ℕ) (m : Message)
    (z : Signature CappedWriter.size) : Prop where
  reached : ∃ i < t, signingAt a.old i m ∧ a.old.Agree i ∧ a.old.Active i
  old : evalWithAnswerFn a.old.h (programs .sign (a.old.sk,m)) = some z
  target : evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some z
  kept : a.old.kept (a.old.place m z)
  live : v.kept (v.place m z)
  away : a.old.place m z ≠ p
  place : a.old.place m z = v.place m z
  ticket : issuedKey a.old m z = issuedKey v m z

variable {D : Finset Query} {C : Type} {v : Trial Empty} {p : P}
    (a : VisitWitness v D C p)

theorem sameIssuedKey (m : Message) (z : Signature CappedWriter.size) :
    issuedKey a.old m z = issuedKey v m z := by
  dsimp only [issuedKey]
  have eq := a.hashEq (q := _root_.Alias29.U2752.Issued.SplitSalt.ask m
    (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z))
  rw [eq (by
    rintro ⟨j,e⟩
    let atom := Atom.ring 1 (siteIndex p j.1) 7 j.2 (a.pair.zeros j.1).1 (a.pair.zeros j.1).2
    apply (atom.fields p).unframed
    change (unpackWord (ringQuery (packets p a.pair.zeros j)).2 0).toNat = 3
    rw [e]
    simp only [_root_.Alias29.U2752.Issued.SplitSalt.ask,msg,
      query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
    rfl)]

theorem earlierIssue (point : a.old.P = v.P)
    (active : ∀ r, r ≠ p → a.old.kept r → v.kept r)
    {j t : ℕ} (le : a.stop ≤ j) (first : a.old.First j p) (lt : t < a.stop)
    {q : Query} {es : History CappedWriter.size} (ask : Ask a.old.p a.old.tree a.old.x t q es)
    {m : Message} {z : Signature CappedWriter.size}
    (mem : Event.issue m (some z) ∈ es) : EarlierIssue a t m z := by
  obtain ⟨k₀,r₀,node₀⟩ := ask
  have event : Event.issue m (some z) ∈ (Run a.old.p a.old.tree a.old.x t).1.2 := by
    rw [node₀]
    exact mem
  have tj := lt_of_lt_of_le lt le
  obtain ⟨i,k,h,r,it,node,_,out,_⟩ :=
    VerifierRelease.first_issue (pg := programs) (sk := a.old.sk) (h := a.old.h)
      (p := a.old.p) (t := a.old.tree) (x := a.old.x) (N := t)
      (fun u hu => first.2.1 u (hu.trans tj.le)) event
  have ij := lt_trans it tj
  have ag := first.2.1 i ij.le
  have act := first.2.2.2.2.2.1 i ij ⟨m,k,h,r,node⟩
  have sg : signingAt a.old i m :=
    ⟨k,h,congrArg Prod.fst ((show real programs a.old.sk a.old.h a.old.p a.old.tree i = _
      from ag).trans node)⟩
  obtain ⟨y,other,on⟩ := act m k h r node
  have yz := Option.some.inj (other.symm.trans out)
  subst y
  have ne : a.old.place m z ≠ p := fun e => unkept a.old first (e ▸ on)
  have place := samePlace a point m z
  refine ⟨⟨i,it,sg,ag,act⟩,out,?_,on,?_,ne,place,sameIssuedKey a m z⟩
  · have reads := a.earlier i (lt_trans it lt) m sg
    have same := CappedWriter.covered a.old.h v.h (programs .sign (a.old.sk,m))
      (fun q hq => a.hashEq (reads q hq))
    rw [← a.seed,← same.1]
    exact out
  · rw [← place]
    exact active _ ne on

abbrev IssueGrant := Message → Signature CappedWriter.size → Query → Prop

def PriorGrants (t : ℕ) (es : History CappedWriter.size) (q : Query)
    (L R : IssueGrant) (oldBit newBit : Bool) : Prop :=
  (oldBit = true ↔ ∃ m z, Event.issue m (some z) ∈ es ∧ L m z q) ∧
  (newBit = true ↔ ∃ m z, Event.issue m (some z) ∈ es ∧ R m z q) ∧
  (∀ m z, Event.issue m (some z) ∈ es → EarlierIssue a t m z → (L m z q ↔ R m z q))

theorem priorAvailability (point : a.old.P = v.P)
    (active : ∀ r, r ≠ p → a.old.kept r → v.kept r)
    {j t : ℕ} (le : a.stop ≤ j) (first : a.old.First j p) (lt : t < a.stop)
    {addr q : Query} {es : History CappedWriter.size}
    (ask : Ask a.old.p a.old.tree a.old.x t addr es)
    {L R : IssueGrant} {oldBit newBit : Bool}
    (h : PriorGrants a t es q L R oldBit newBit) : oldBit = newBit := by
  rw [Bool.eq_iff_iff,h.1,h.2.1]
  constructor
  · rintro ⟨m,z,mem,ok⟩
    exact ⟨m,z,mem,(h.2.2 m z mem (earlierIssue a point active le first lt ask mem)).mp ok⟩
  · rintro ⟨m,z,mem,ok⟩
    exact ⟨m,z,mem,(h.2.2 m z mem (earlierIssue a point active le first lt ask mem)).mpr ok⟩

#print axioms priorAvailability
#print axioms sameIssuedKey
#print axioms earlierIssue
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
