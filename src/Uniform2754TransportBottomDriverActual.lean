import Uniform2754TransportBottomDriverEvent
namespace Uniform2754.Compiler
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

variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)

variable (sk : SecretKey) (oracle : Table → Hash)

def Lost (T : Table) : Prop :=
  ∀ out (h : Success m pos key policy T fuel out),
    let w := physicalLayout m pos
    let a := menusAt m pos key policy T fuel out h
    let u := studyAt m pos key policy T fuel out h again fs
    let z := setup (evidence policy T) out (w.build a u).excluded
    let H := oracle T
    let t := compile pg adv tp z.2
    let x := original (w.build a u)
    let r := execute H tp (count (after pg sk adv) 0) 0
    Consistent H T ∧ evalWithAnswerFn H (pg .keygen sk) = some z.2 ∧
    3 ≤ calls H (pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (pg .sign (sk,msg))) ∧
    (r.1 = true ∧ r.2 ≤ Q) ∧
    ∀ draw, Retained w a u T draw →
      let srv := install w a u draw z.1
      (∀ i : Fin (Q-2), real pg sk H srv t i.val = (srv.machine t).run x i.val →
        Outside w a u draw z.1 pg sk H t (real pg sk H srv t i.val)) ∧
      ((srv.machine t).run x (Q-2)).1 ≠ (.done true,(Raw.eval H pg sk t).2.2.reverse)

theorem lost_price (f : Table → ℚ) (one : ∀ T, f T ≤ 1)
    (lost : ∀ T, 0 < f T → Lost m pos key policy fuel again fs pg tp adv Q setup sk oracle T) :
    (∑ U ∈ successes m pos key policy fuel, f U) ≤
      ((Q-2 : ℕ) * Menu.f) * (successes m pos key policy fuel).card := by
  apply event_price m pos key policy fuel again fs pg tp adv (Q-2) setup f one
  intro T out h draw ret positive
  obtain ⟨cons,kg,floor,low,win,rest⟩ := lost T positive out h
  obtain ⟨good,diff⟩ := rest draw ret
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let z := setup (evidence policy T) out (w.build a u).excluded
  have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (installed_transfer w a u draw z.1 pg sk (oracle T) T tp adv z.2 cons ht ret
    kg floor low Q win good).resolve_left diff

#print axioms lost_price
end
end Uniform2754.Compiler
