import Uniform2754TransportBottomDriverAdapt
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

def Win (U : Table) (pk : PublicKey) : Prop :=
  let H := oracle U
  let result := execute H z.tp (count (after z.pg sk z.adv) 0) 0
  Consistent H U ∧ evalWithAnswerFn H (z.pg .keygen sk) = some pk ∧
    3 ≤ calls H (z.pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (z.pg .sign (sk,msg))) ∧
    (result.1 = true ∧ result.2 ≤ Q)

def External : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  let serv := install w a u draw (taped c.1 (gate w) d)
  ∀ i : Fin (Q-2), real z.pg sk (oracle U) serv t i.val =
    walk w a u draw c.1 t (gate w) d i.val →
    Other w a u draw (oracle U) c.1 z.pg sk t (walk w a u draw c.1 t (gate w) d i.val)

def Returned : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  (walk w a u draw c.1 t (gate w) d (Q-2)).1 =
    (.done true,(Raw.eval (oracle U) z.pg sk t).2.2.reverse)

def Joined : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  AgreesOff w T U a u ∧ Installed w a u (physicalDraw w a u T) c.1 t d U

theorem replay (j : z.Joined Q T out h d U) (ok : z.External Q sk oracle T out h d U)
    (win : z.Win Q sk oracle U (z.cfg T out h).2) :
    z.Returned Q sk oracle T out h d U ∨ 1 ≤ z.guesses d T := by
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  let serv := install w a u draw (taped c.1 (gate w) d)
  obtain ⟨consistent,kg,floor,low,passed⟩ := win
  have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  have ret : Retained w a u T draw := fun _ _ _ => rfl
  have tr := transfer w a u (original (w.build a u)) z.pg sk (oracle U) serv z.tp z.adv c.2
    kg floor low Q passed (by
      intro _ i same
      rw [same]
      exact correct w a u T U draw (oracle U) c.1 z.pg sk t d j.1 ht ret consistent j.2 i (ok i same))
  rcases tr with good|⟨i,clash⟩
  · exact Or.inl good
  right
  rw [z.guess_eq d T out h]
  exact Action.single w (w.build a u).excluded (dummy z.m) (z.tests d T out h draw) _ i
    (Action.clash_hit w (dummy z.m) _ a u _ (admitted _) clash)

#print axioms replay
end Config
end
end Uniform2754.Compiler.Tape
