import Uniform2754TransportBottomDriverLivePay
namespace Uniform2754.Compiler.Channel.Live
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
variable {sz : Sizes} {D : Type} (c : Channel sz D) (x : D → Label)
    (decode : Query → Option (Salt × Message))
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L j : ℕ) (state : State) (F : List (RunState sz D) → ℝ≥0∞)

structure Agrees (c v : Channel sz D) (i : ℕ) : Prop where
  grant : ∀ h : History sz, h.length < i → c.grant h = v.grant h
  payload : ∀ h : History sz, h.length < i → c.payload h = v.payload h
  fiber : ∀ h : History sz, h.length < i → c.fiber h = v.fiber h
  other : ∀ h : History sz, h.length < i → c.other h = v.other h

theorem pay_same (v : Channel sz D) (i : ℕ) (ok : Agrees c v i) (enough : j < n)
    (bound : es.length + j ≤ i) (safe : t.Safe L) :
    pay d c x decode t es rel n L j state F = pay d v x decode t es rel n L j state F := by
  induction j generalizing t es rel n L state F with
  | zero => rw [pay_zero,pay_zero]
  | succ j ih =>
    have before : es.length < i := by omega
    cases n with
    | zero => omega
    | succ n =>
      cases t with
      | done => rfl
      | ask q k =>
        cases e : decode q with
        | none =>
          rw [pay_other (e:=e),pay_other (e:=e)]
          simp only [ok.other es before]
          apply congrEV
          intro y _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
        | some z =>
          rcases z with ⟨r,m⟩
          rw [pay_hash (e:=e),pay_hash (e:=e)]
          simp only [ok.fiber es before]
          apply congrEV
          intro p _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
      | sign m k =>
        cases L with
        | zero => exact False.elim safe
        | succ L =>
          rw [pay_sign,pay_sign]
          simp only [ok.grant es before,ok.payload es before]
          apply congrEV
          intro p _
          exact ih _ _ _ _ _ _ _ (by omega) (by simp;omega) (safe _)
#print axioms pay_same
end
end Uniform2754.Compiler.Channel.Live
