import Uniform2754TransportBottomDriverCoupling
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
open OracleComp OracleSpec
open _root_.Alias29.Contest
variable (T U : Table) (draw : Layout.Output K → Label → Menu.Extra) (H : Hash)
    (p : Service sz (K × Coord)) (pg : Programs sz) (sk : SecretKey) (t : Raw sz Bool)
    (d : Tape n)

theorem reply (safe : AgreesOff w T U a u) (ht : w.FromTable a u T)
    (ret : Retained w a u T draw) (consistent : Consistent H U)
    (q : Query) (r : K × Coord → Bool) (hr : Forward r)
    (clear : Clears w a u (original (w.build a u)) q r) (other : BitVec 256)
    (unseen : (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = H q) :
    resolver w a u draw (PublicRun.visible (original (w.build a u)) r) q other = H q := by
  rw [resolver,available_eq]
  split
  · rename_i e
    have seen := e.choose_spec
    have cl : ∀ j, chosen a j = e.choose → r j = true := by
      intro j hj
      rw [← hj] at seen
      exact hr j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)
    rw [recognized_iff] at seen
    have sv := w.saved_answer a u T ht seen.1
    rw [stored,supplied_eq w a u r _ cl,ret e.choose seen.1 seen.2.1,←sv,answer,fill_eq]
    rw [consistent q ((w.build a u).cell (original (w.build a u)) (w.read e.choose)) seen.2.2.2.symm,safe _ (fun h => h.2 _ (.inl ⟨_,seen.1,rfl⟩) rfl)]
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)

def Other (state : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match state.1.1 with
  | .done _ => True
  | .ask q _ => cached q state.1.2 = none → ¬selectedRegion w q →
      p.answer state.1.2 q (PublicRun.visible x state.2) = H q
  | .sign m _ =>
      p.sign state.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge state)) =
        evalWithAnswerFn H (pg .sign (sk,m))

theorem correct (safe : AgreesOff w T U a u) (ht : w.FromTable a u T)
    (ret : Retained w a u T draw) (consistent : Consistent H U)
    (copied : Installed w a u draw p t d U) (i : Fin n)
    (ok : Other w a u draw H p pg sk t (walk w a u draw p t (gate w) d i.val)) :
    Correct w a u (original (w.build a u)) pg sk H (install w a u draw (taped p (gate w) d))
      t (walk w a u draw p t (gate w) d i.val) := by
  let state := walk w a u draw p t (gate w) d i.val
  have hr : Forward state.2 := by
    have r : state.2 = publicSet p.grant state.1.2 :=
      released w a u draw (taped p (gate w) d) t (original (w.build a u)) i.val
    rw [r]
    exact public_forward _ _
  unfold state at hr
  generalize he : walk w a u draw p t (gate w) d i.val = b at hr ok ⊢
  rcases b with ⟨⟨z,es⟩,r⟩
  cases z with
  | done => trivial
  | sign => exact ok
  | ask q k =>
    intro fresh clear
    apply reply w a u T U draw H safe ht ret consistent q r hr clear
    intro off
    by_cases use : selectedRegion w q
    · exact agrees w a u draw p t d U copied H consistent i q k es r he fresh off use
    have eq := ok fresh use
    simp [taped,gate,use,eq]

#print axioms correct
end
end Uniform2754.Compiler.Tape
