import Uniform2752NonceNoIssue
import Uniform2752NonceFirstRead
import ReaderGrantClosure2752

/-! Strict grants at the two row-two children. ReaderInstalledProducer2752 §1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2752
open _root_.Alias29.U2754.DigestP (Point)
open _root_.Alias29.Digest (Ticket)
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.Event (Grant)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def childZero (x : Position) (i : Fin 256) (b : Bool) : Loc :=
  (x, ⟨2, by decide⟩, Bottom.child ⟨i.val, by omega⟩ b, 0)

def locator : Locator := fun x i => (childZero x i false, childZero x i true)

def tickets (pt : Point) (h : Hash) (es : History CappedWriter.size) (p : P) :
    Set Ticket :=
  {b | ∃ m sig, Event.issue m (some sig) ∈ es ∧
    Short2755.Primary.RootGame.Alias29.Draw2754P.read pt
      (h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))).toFin = (p,b)}

def available (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (es : History CappedWriter.size) (l : Loc) : Bool :=
  decide (∃ p, l.1 = widen (packed p) ∧ ∃ n,
    Grant (k p) (fun t : ↥(tickets pt h es p) => t.val) A n
      l.2.1.val l.2.2.1 l.2.2.2.val)

theorem grantTicket {H : Type} {k : Fin 3} {a : H → Ticket}
    {A : ℕ → ℕ} {n j e : ℕ} {i : Site}
    (g : Grant k a A n j i e) : Nonempty H := by
  induction n generalizing j i e with
  | zero => exact False.elim g
  | succ n ih =>
    rw [Grant] at g
    rcases g with old | ⟨t,_⟩ | ⟨t,_⟩ | up | ⟨_,_,left,_⟩
    · exact ih old
    · exact ⟨t⟩
    · exact ⟨t⟩
    · exact ih up
    · exact ih left

variable {K V : Type}

theorem unavailable (w : Trial K) {p : P} {j i : ℕ}
    (first : w.First j p) (le : i ≤ j)
    (k : P → Fin 3) (A : ℕ → ℕ) (l : Loc)
    (pos : l.1 = widen (packed p)) :
    available w.P w.h k A (Run w.p w.tree w.x i).1.2 l ≠ true := by
  intro h
  unfold available at h
  obtain ⟨q,hq,n,g⟩ := of_decide_eq_true h
  have same : q = p := position_inj (hq.symm.trans pos)
  subst q
  obtain ⟨t⟩ := grantTicket g
  obtain ⟨m,sig,event,eq⟩ := t.property
  obtain ⟨s,hs,_,off⟩ := noPriorIssue w first le event
  have idSig : sig = s := Option.some.inj hs
  subst s
  exact off (congrArg Prod.fst eq)

theorem hidden (w : Trial K) (G : ReaderGateP CappedWriter.size K V)
    (d : Tp w.N) (service : w.p = (schema G.Δ).service d)
    (k : P → Fin 3) (A : ℕ → ℕ)
    (rel : G.zavail = available w.P w.h k A)
    (layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = locator r.p r.site)
    {p : P} {j i : ℕ} (first : w.First j p) (le : i ≤ j) (z : Zeros p) :
    ¬ releasedAt G w.x w.tree d p z i := by
  rintro ⟨u,hu⟩
  rw [← service, rel, layout _ (valid_packet p z u)] at hu
  exact unavailable w first le k A _ rfl hu

#print axioms locator
#print axioms available
#print axioms grantTicket
#print axioms unavailable
#print axioms hidden
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
