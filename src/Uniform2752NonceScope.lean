import Uniform2752NonceTrial
import Uniform2752AskedFootprint

/-! A finite scope for both kinds of requests. See NonceRun2752.md. -/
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
open _root_.Alias29.Contest (footprint)
open Uniform2752.Asked (calls_subset_footprint eval_on_calls)
open Finset
attribute [local irreducible] footprint
variable {D : Finset Query} {H : Hash}

def signScope (sk : SecretKey) (m : Message) :=
  footprint (liftM (programs .sign (sk,m)) : OracleComp World (Option (Signature CappedWriter.size)))

def rawScope (sk : SecretKey) : Raw CappedWriter.size Bool → Finset Query :=
  Raw.rec (motive := fun _ => Finset Query) (fun _ => ∅)
    (fun q _ tails => insert q (univ.biUnion tails))
    (fun m _ tails => signScope sk m ∪ univ.biUnion tails)

theorem scopeStep (agree : ∀ q ∈ D, H q = w.h q)
    (s : RunState CappedWriter.size (K × Coord)) (sub : rawScope w.sk s.1.1 ⊆ D) :
    follow programs w.sk H w.p s = follow programs w.sk w.h w.p s ∧
    rawScope w.sk (follow programs w.sk w.h w.p s).1.1 ⊆ D := by
  rcases s with ⟨⟨raw,es⟩,rel⟩
  cases raw with
  | done b => exact ⟨rfl,sub⟩
  | ask q k =>
    change insert q (univ.biUnion fun v => rawScope w.sk (k v)) ⊆ D at sub
    have eq := agree q (sub (mem_insert_self ..))
    refine ⟨by simp only [follow,honest,eq],?_⟩
    intro r hr
    exact sub (mem_insert_of_mem (mem_biUnion.mpr ⟨w.h q,mem_univ _,hr⟩))
  | sign m k =>
    change signScope w.sk m ∪ (univ.biUnion fun v => rawScope w.sk (k v)) ⊆ D at sub
    have eq : evalWithAnswerFn H (programs .sign (w.sk,m)) =
        evalWithAnswerFn w.h (programs .sign (w.sk,m)) :=
      eval_on_calls _ _ _ (fun q hq =>
        agree q (sub (mem_union.mpr (.inl (calls_subset_footprint _ _ _ hq)))))
    refine ⟨by simp only [follow,honest,eq],?_⟩
    intro r hr
    exact sub (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨evalWithAnswerFn w.h (programs .sign (w.sk,m)),mem_univ _,hr⟩)))

theorem scopeWalk (agree : ∀ q ∈ D, H q = w.h q) (sub : rawScope w.sk w.tree ⊆ D) (i : ℕ) :
    real programs w.sk H w.p w.tree i = real programs w.sk w.h w.p w.tree i ∧
    rawScope w.sk (real programs w.sk w.h w.p w.tree i).1.1 ⊆ D := by
  induction i with
  | zero => exact ⟨rfl,sub⟩
  | succ i ih =>
    rw [real_succ,real_succ,ih.1]
    exact scopeStep w agree _ ih.2

#print axioms scopeStep
#print axioms scopeWalk
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
