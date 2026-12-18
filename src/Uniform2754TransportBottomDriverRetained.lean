import Uniform2754TransportBottomDriverPair
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord)) (t : Raw sz Bool)

def physicalDraw (o : Output K) (_ : Label) :=
  Menu.extra (T ((w.build a u).cell (original (w.build a u)) (w.read o)))

theorem same_resolver (ret : Retained w a u T draw) (r : K × Coord → Bool)
    (hr : Forward r) (q : Query) (other : BitVec 256) :
    let v := PublicRun.visible (original (w.build a u)) r
    resolver w a u draw v q other = resolver w a u (physicalDraw w a u T) v q other := by
  dsimp only [resolver]
  rw [available_eq]
  split
  · rename_i e
    have h := e.choose_spec
    have cl : ∀ j, chosen a j = e.choose → r j = true :=
      by
        intro j hj
        rw [← hj] at h
        exact hr j (w.clear_inputs a u r j h.2.1 h.2.2.1)
    rw [stored,stored,supplied_eq w a u r e.choose cl,ret e.choose h.1 h.2.1]
    rfl
  rfl

theorem released (x : K × Coord → Label) (n : ℕ) :
    let s := ((install w a u draw p).machine t).run x n
    s.2 = publicSet p.grant s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let run := (install w a u draw p).machine t
    change (run.run x n).2 = publicSet p.grant (run.run x n).1.2 at ih
    change (run.step x (run.run x n)).2 = publicSet p.grant (run.step x (run.run x n)).1.2
    generalize run.run x n = z at ih ⊢
    rcases z with ⟨⟨b,es⟩,r⟩
    change r = publicSet p.grant es at ih
    subst r
    funext j
    cases b with
    | done | ask =>
      simp [run,PublicRun.step,PublicRun.merge,Service.machine,Service.next,Service.offer,publicSet]
    | sign m k =>
      simp only [run,PublicRun.step,PublicRun.merge,Service.machine,Service.next,Service.offer,publicSet,install]
      cases e : publicSet p.grant es j with
      | false => simp
      | true =>
        exact (enlarges (fun i => publicSet p.grant es i || p.grant es m i) j
          (by simp [e])).symm

theorem retained_run (ret : Retained w a u T draw) (n : ℕ) :
    let x := original (w.build a u)
    ((install w a u draw p).machine t).run x n =
      ((install w a u (physicalDraw w a u T) p).machine t).run x n := by
  let x := original (w.build a u)
  let s := (install w a u draw p).machine t
  let y := (install w a u (physicalDraw w a u T) p).machine t
  change s.run x n = y.run x n
  induction n with
  | zero => simp only [s,y,PublicRun.run,Service.machine]
  | succ n ih =>
    have hr : Forward (s.run x n).2 := by
      rw [show (s.run x n).2 = publicSet p.grant (s.run x n).1.2 from released w a u draw p t x n]
      exact public_forward _ _
    rw [PublicRun.run,PublicRun.run,←ih]
    generalize s.run x n = z at hr ⊢
    rcases z with ⟨⟨b,es⟩,r⟩
    have merge : s.merge ((b,es),r) = y.merge ((b,es),r) := by
      funext j
      cases b <;> simp [s,y,PublicRun.merge,Service.machine,Service.offer,install]
    unfold PublicRun.step
    rw [← merge]
    cases b with
    | done | sign => simp only [s,y,Service.machine,Service.next,install]
    | ask q k =>
      have mr : s.merge ((.ask q k,es),r) = r := by
        funext j
        simp [s,PublicRun.merge,Service.machine,Service.offer]
      rw [mr]
      simp only [s,y,x,Service.machine,Service.next,install]
      rw [same_resolver w a u T draw ret r hr q]

#print axioms retained_run
end
end Uniform2754.Compiler
