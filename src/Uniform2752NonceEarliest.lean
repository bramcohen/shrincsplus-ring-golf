import Uniform2752NonceSession

/-! Choose the earliest paying sign, including rejected visits. See NonceRun2752.md. -/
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
variable {D : Finset Query} {C : Type} {p : P} {f g : Tab D}

def paysAt (p : P) (i : ℕ) : Prop :=
  ∃ m, signingAt w i m ∧ p ∈ signPayments w.sk m w.h

structure PaySupport (p : P) (zeros : Zeros p) (j : ℕ) : Prop where
  issued : ∀ m sig, signingAt w j m →
    evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some sig → w.place m sig = p →
    p ∈ signPayments w.sk m w.h
  read : ∀ i < j, ∀ m, signingAt w i m →
    ∀ q ∈ queryList w.h (programs .sign (w.sk,m)), CutCell p zeros q →
      p ∈ signPayments w.sk m w.h

theorem earliest (v : Trial K) (r : Fibre C p f g)
    (source : w.h = extend D ∅ f) (target : v.h = extend D ∅ g)
    (seed : w.sk = v.sk) (tree : w.tree = v.tree)
    (clear : w.Clear) {j : ℕ} (first : w.First j p)
    (support : PaySupport w p r.zeros j) :
    ∃ a : VisitWitness v D C p, a.old = w ∧ a.stop ≤ j ∧ a.old.First j p ∧
      a.pair.zeros = r.zeros := by
  obtain ⟨time,ag,_,_,_,_,_,m,k,es,rel,sig,node,out,loc⟩ := id first
  have sign : signingAt w j m :=
    ⟨k,es,congrArg Prod.fst ((show real programs w.sk w.h w.p w.tree j = _
      from ag j le_rfl).trans node)⟩
  have hit : paysAt w p j := ⟨m,sign,support.issued m sig sign out loc⟩
  have ex : ∃ i, paysAt w p i := ⟨j,hit⟩
  have le : Nat.find ex ≤ j := Nat.find_min' ex hit
  obtain ⟨msg,sg,paid⟩ := Nat.find_spec ex
  have earlier : ∀ i < Nat.find ex, ∀ n, signingAt w i n →
      ∀ q ∈ queryList w.h (programs .sign (w.sk,n)), ¬ CutCell p r.zeros q := by
    intro i lt n atI q mem cut
    exact Nat.find_min ex lt ⟨n,atI,support.read i (lt_of_lt_of_le lt le) n atI q mem cut⟩
  exact ⟨⟨w,f,g,r,source,target,seed,tree,Nat.find ex,lt_of_le_of_lt le time,clear,
    ag _ le,msg,sg,paid,earlier⟩,rfl,le,first,rfl⟩

#print axioms earliest
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
