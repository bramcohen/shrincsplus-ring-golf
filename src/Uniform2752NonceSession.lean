import Uniform2752NonceStamp
import Uniform2752NonceFirstRead

/-! Replay on the actual public history, excluding the marked sign. See NonceRun2752.md. -/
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
open _root_.Alias29.Contest (extend)
open Uniform2752.Reader.Program (queryList)
open Physical (deletedAt)
variable {D : Finset Query} {B : Type}

structure VisitWitness (v : Trial K) (D : Finset Query) (B : Type) (p : P) where
  old : Trial K
  f : Tab D
  g : Tab D
  pair : Fibre B p f g
  source : old.h = extend D ∅ f
  target : v.h = extend D ∅ g
  seed : old.sk = v.sk
  tree : old.tree = v.tree
  stop : ℕ
  time : stop < old.N
  clear : old.Clear
  agree : old.Agree stop
  msg : Message
  sign : signingAt old stop msg
  paid : p ∈ signPayments old.sk msg old.h
  earlier : ∀ i < stop, ∀ m, signingAt old i m →
    ∀ q ∈ queryList old.h (programs .sign (old.sk,m)), ¬ CutCell p pair.zeros q

theorem sessionNext (i : ℕ) :
    sessionAt w (i+1) = honest programs w.sk w.h (sessionAt w i) := by
  unfold sessionAt
  rw [real_succ]
  rfl

namespace VisitWitness
variable {v : Trial K} {p : P} (a : VisitWitness v D B p)

theorem hashEq {q : Query} (off : ¬ CutCell p a.pair.zeros q) : a.old.h q = v.h q := by
  rw [a.source,a.target]
  exact a.pair.off off

theorem sameStep {i : ℕ} (lt : i < a.stop) (eq : sessionAt a.old i = sessionAt v i)
    (avoid : ¬ deletedAt a.old.p a.old.tree a.old.x p a.pair.zeros i) :
    sessionAt a.old (i+1) = sessionAt v (i+1) := by
  have prior := prefix_agree programs a.old.sk a.old.h a.old.p a.old.tree a.old.x a.agree i lt.le
  rw [sessionNext,sessionNext,← eq,← a.seed]
  rcases e : sessionAt a.old i with ⟨raw,es⟩
  cases raw with
  | done b => rfl
  | ask q k =>
    have out : ¬ CutCell p a.pair.zeros q := by
      rintro ⟨j,rfl⟩
      apply avoid
      refine ⟨j,es,k,(Run a.old.p a.old.tree a.old.x i).2,Prod.ext ?_ rfl⟩
      exact (congrArg Prod.fst prior.symm).trans e
    simp only [honest,a.hashEq out]
  | sign m k =>
    have cells := a.earlier i lt m ⟨k,es,e⟩
    have same := (CappedWriter.covered a.old.h v.h (programs .sign (a.old.sk,m))
      (fun q hq => a.hashEq (cells q hq))).1
    simp only [honest,same]

theorem slot : ∃ k : Fin 15, (signPayments v.sk a.msg v.h)[k.val]? = some p := by
  have paid := a.paid
  rw [a.source,a.seed] at paid
  obtain ⟨k,_,right⟩ := commonSlot v.sk a.msg a.pair paid
  rw [a.target]
  exact ⟨k,right⟩

def serial : Serial :=
  (⟨realOrdinal a.old a.stop,signRoom a.old (signingAtReal a.old a.sign)⟩,a.slot.choose)

theorem stamped (eq : sessionAt a.old a.stop = sessionAt v a.stop) : Stamp v a.serial p := by
  obtain ⟨k,es,node⟩ := a.sign
  exact ⟨a.stop,a.msg,⟨k,es,eq.symm.trans node⟩,
    congrArg (fun s => CappedWriter.issues s.2) eq.symm,a.slot.choose_spec⟩

#print axioms hashEq
#print axioms sameStep
#print axioms slot
#print axioms stamped
end VisitWitness
#print axioms sessionNext
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
