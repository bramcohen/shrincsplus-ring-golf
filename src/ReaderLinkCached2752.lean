import ReaderLinkPublic2752
import ReaderLinkSetup2752

/-! ReaderLinkCached2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open OracleComp Uniform2754.Compiler
open _root_.Alias29.Contest (extend Programs)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {sz : Sizes}
open _root_.Uniform2752.Reader.Program (queryList)
open _root_.Uniform2752.Reader.FocusedFoot (queryList_and_eval_eq)

variable {K : Type} (pg : Programs sz) (sk : SecretKey)
    (p : Service sz K) (t : Raw sz Bool) (f : Tab D)

def withReads (h : Hash) (es : History sz) : Hash := fun q => (cached q es).getD (h q)

def cachedReply (h : Hash) : Reply sz :=
  fun es m => evalWithAnswerFn (withReads h es) (pg .sign (sk,m))

def prepared (U : Finset Query) : Session sz → Prop
  | (.sign m _,es) =>
    ∀ q ∈ queryList (extend D ∅ f) (pg .sign (sk,m)), q ∈ hidden D U →
      ∃ v, cached q es = some v
  | _ => True

theorem prepared_step (U : Finset Query) (s : Session sz)
    (ready : prepared pg sk f U s)
    (sound : ∀ q v, cached q s.2 = some v → v = extend D ∅ f q) :
    matchesSign (cachedReply pg sk (extend D ∅ (mask U f))) pg sk (extend D ∅ f) s := by
  rcases s with ⟨raw,es⟩
  cases raw with
  | done | ask => trivial
  | sign m k =>
    simp only [prepared] at ready
    simp only [matchesSign,cachedReply]
    symm
    refine (queryList_and_eval_eq _ _ _ ?_).2
    intro q hit
    unfold withReads
    cases h : cached q es with
    | some v => exact (sound q v h).symm
    | none =>
      have miss : q ∉ hidden D U := by
        intro mem
        obtain ⟨v,eq⟩ := ready q hit mem
        rw [h] at eq
        contradiction
      by_cases mem : q ∈ D
      · have he : mask U f ⟨q,mem⟩ = f ⟨q,mem⟩ := if_neg miss
        simp only [Option.getD,extend,dif_pos mem,he]
      · simp only [Option.getD,extend,dif_neg mem]

theorem cached_real (U : Finset Query) (i : ℕ)
    (ready : ∀ j < i, prepared pg sk f U (real pg sk (extend D ∅ f) p t j).1) :
    replay (cachedReply pg sk (extend D ∅ (mask U f))) t f i =
      (real pg sk (extend D ∅ f) p t i).1 := by
  apply replay_real
  intro j hj
  exact prepared_step pg sk f U _ (ready j hj) (cache_true pg sk (extend D ∅ f) p t j)

#print axioms prepared_step
#print axioms cached_real
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
