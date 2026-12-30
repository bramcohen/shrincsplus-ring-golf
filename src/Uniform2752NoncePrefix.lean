import Uniform2752NonceNoIssue
import Uniform2752NoncePaidInputs

/-! The seed and kept tests on a transferred prefix. See NonceRun2752.md. -/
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
variable {D : Finset Query} {C : Type} {v : Trial K} {p : P}

theorem samePlace (a : VisitWitness v D C p) (point : a.old.P = v.P)
    (m : Message) (z : Signature CappedWriter.size) : a.old.place m z = v.place m z := by
  unfold CappedWriter.Trial.place
  rw [point]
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

theorem keptEarlier (a : VisitWitness v D C p) (point : a.old.P = v.P)
    {j : ℕ} (first : a.old.First j p)
    (test : ∀ r, r ≠ p → ∃ o : Observation p,
      (a.old.kept r → o.seen a.old.h 0) ∧ (o.seen v.h 0 → v.kept r)) :
    KeepEarlier a := by
  intro i _ m _ z _ kept
  rw [← samePlace a point m z]
  have ne : a.old.place m z ≠ p := fun eq => unkept a.old first (eq ▸ kept)
  obtain ⟨o,old,new⟩ := test _ ne
  exact new ((o.unchanged a 0).mp (old kept))

theorem noNewSeed (a : VisitWitness v D C p) {i : ℕ} (lt : i < a.stop)
    (same : sessionAt a.old i = sessionAt v i) (ag : v.Agree i) : ¬ seedAt v i := by
  rintro ⟨q,es,⟨k,rel,e⟩,miss,gen⟩
  have old := prefix_agree programs a.old.sk a.old.h a.old.p a.old.tree a.old.x a.agree i lt.le
  have here : (Run a.old.p a.old.tree a.old.x i).1 = (Raw.ask q k,es) :=
    (congrArg Prod.fst old.symm).trans (same.trans
      (congrArg Prod.fst ((show real programs v.sk v.h v.p v.tree i = _ from ag).trans e)))
  have node : Run a.old.p a.old.tree a.old.x i =
      ((Raw.ask q k,es),(Run a.old.p a.old.tree a.old.x i).2) := Prod.ext here rfl
  have matchSeed : Gen a.old.sk q := by rw [a.seed]; exact gen
  exact a.clear.2.1 (gen_list a.old.sk a.old.p a.old.tree a.old.x
    (lt_trans lt a.time) node miss matchSeed)

#print axioms samePlace
#print axioms keptEarlier
#print axioms noNewSeed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
