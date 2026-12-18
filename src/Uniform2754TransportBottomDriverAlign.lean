import Uniform2754TransportBottomDriverTerminal
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (x : K × Coord → Label) (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool)

def Matches (q : Query) (o : Output K) :=
  examined a o ∧ middle o ∧ addr q = (w.build a u).keys x (w.read o)

def Clears (q : Query) (r : K × Coord → Bool) :=
  ∀ o, Matches w a u x q o →
    w.Recognized a u r (PublicRun.visible x r) (addr q) o

/-- Conditions on replies at common prefixes only. Repeated queries impose
no conditions. A first read outside the examined middle is priced elsewhere. -/
def Correct (s : Session sz × (K × Coord → Bool)) : Prop :=
  match s.1.1 with
  | .done _ => True
  | .ask q _ => cached q s.1.2 = none → Clears w a u x q s.2 →
      p.answer s.1.2 q (PublicRun.visible x s.2) = h q
  | .sign m _ =>
      p.sign s.1.2 m (PublicRun.visible x ((p.machine t).merge s)) =
        evalWithAnswerFn h (pg .sign (sk,m))

theorem transition (s : Session sz × (K × Coord → Bool))
    (saved : ∀ q v, cached q s.1.2 = some v → v = h q)
    (ok : Correct w a u x pg sk h p t s)
    (clear : ∀ o, examined a o → middle o →
      (p.machine t).request s.1 = (w.build a u).keys x (w.read o) →
      w.Recognized a u s.2 (PublicRun.visible x s.2) ((p.machine t).request s.1) o) :
    follow pg sk h p s = (p.machine t).step x s := by
  rcases s with ⟨⟨z,es⟩,r⟩
  cases z with
  | done => rfl
  | sign m k =>
    change p.sign es m _ = _ at ok
    change ((k _, Event.issue m _ :: es),_) =
      ((k (p.sign es m _), Event.issue m (p.sign es m _) :: es),_)
    rw [ok]; rfl
  | ask q k =>
    have eq : (p.machine t).merge ((Raw.ask q k,es),r) = r := by
      funext j
      simp [PublicRun.merge,Service.machine,Service.offer]
    have e : (cached q es).getD (p.answer es q (PublicRun.visible x r)) = h q := by
      cases he : cached q es with
      | some v => exact saved q v he
      | none =>
        apply ok he
        exact fun o ho => clear o ho.1 ho.2.1 ho.2.2
    rw [PublicRun.step,eq]
    change ((k (h q),Event.read q (h q)::es),_) =
      ((k _,Event.read q _ :: es),r)
    rw [e]
    exact Prod.ext rfl eq

theorem align (n : ℕ)
    (good : ∀ i : Fin n, real pg sk h p t i.val = (p.machine t).run x i.val →
      Correct w a u x pg sk h p t (real pg sk h p t i.val)) :
    w.Aligned a u x (p.machine t) (real pg sk h p t) n := by
  refine ⟨rfl,?_⟩
  intro i same s clear
  have e := transition w a u x pg sk h p t _ (cache_true pg sk h p t i.val)
    (good i same) clear
  exact (walk_step pg sk h p ((t,[]),fun _ => false) i.val).trans e

#print axioms align
end
end Uniform2754.Compiler
