import Uniform2754TransportBottomDriverAuthentic
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (d : Tape (Q-2)) (U : Table)

def Faithful : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  ∀ q v, Event.read q v ∈ (Raw.eval (oracle U) z.pg sk t).2.2.reverse →
    selectedRegion w q → protectedHit w a q v.toFin → Produced w a u T c.1 t d q

theorem exhaustive (j : z.Joined Q T out h d U)
    (win : z.Win Q sk oracle U (z.cfg T out h).2) :
    ¬z.External Q sk oracle T out h d U ∨
    1 ≤ z.guesses d T ∨ z.outputs d T = 1 ∨
      (z.Returned Q sk oracle T out h d U ∧ z.Faithful Q sk oracle T out h d U) := by
  by_cases ok : z.External Q sk oracle T out h d U
  · right
    rcases z.replay Q sk oracle T out h d U j ok win with done|charged
    · right
      by_cases hit : z.outputs d T = 1
      · exact Or.inl hit
      refine Or.inr ⟨done,?_⟩
      unfold Faithful
      intro w a u c t q v mem region target
      have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
      have seen : Event.read q v ∈
          (walk w a u (physicalDraw w a u T) c.1 t (gate w) d (Q-2)).1.2 := by
        change (walk w a u (physicalDraw w a u T) c.1 t (gate w) d (Q-2)).1 =
          (.done true,(Raw.eval (oracle U) z.pg sk t).2.2.reverse) at done
        rw [done]
        exact mem
      rcases authentic w a u T c.1 t d q v ht seen region target with genuine|marked
      · exact genuine
      apply (hit _).elim
      rw [outputs,z.get_eq T out h]
      exact (congrArg (fun x : ℚ => 1 - x) marked).trans (sub_zero _)
    exact Or.inl charged
  exact Or.inl ok

def Remaining (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ) : Prop :=
  ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
    0 ≤ rest T d ∧
    (0 < reward U →
      reward U ≤ 1 ∧ z.Win Q sk oracle U (z.cfg T out h).2 ∧
      ((¬z.External Q sk oracle T out h d U ∨ z.outputs d T = 1 ∨
        (z.Returned Q sk oracle T out h d U ∧ z.Faithful Q sk oracle T out h d U)) →
         reward U ≤ rest T d))

theorem account (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ)
    (other : z.Remaining Q sk oracle reward rest) :
    (∑ T ∈ z.good, ∑ _d : Tape (Q-2), reward T) ≤
      ∑ T ∈ z.good, ∑ d, (z.expense d T + rest T d) := by
  refine le_trans (z.coupling (Q-2) reward (fun U b => z.guesses b U + rest U b) ?_) ?_
  · intro R y g b V w a u c t safe copied
    have j : z.Joined Q R y g b V := ⟨safe,copied⟩
    obtain ⟨pos,case⟩ := other R y g b V j
    have nn : 0 ≤ z.guesses b R := by
      rw [z.guess_eq b R y g]
      exact Action.positive _ _ _ _ _
    by_cases won : 0 < reward V
    · obtain ⟨one,win,paid⟩ := case won
      have ext := z.exhaustive Q sk oracle R y g b V j win
      rcases ext with e|charge|e
      · exact (paid (.inl e)).trans (le_add_of_nonneg_left nn)
      · exact (one.trans charge).trans (le_add_of_nonneg_right pos)
      exact (paid (.inr e)).trans (le_add_of_nonneg_left nn)
    exact (le_of_not_gt won).trans (add_nonneg nn pos)
  · rw [sum_comm,sum_comm (s:=z.good)]
    refine sum_le_sum ?_
    intro b _
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add (z.adapt b) le_rfl

#print axioms account
end Config
end
end Uniform2754.Compiler.Tape
