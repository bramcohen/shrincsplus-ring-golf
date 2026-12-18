import Uniform2754TransportBottomDriverTransfer
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport (Table original)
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
    {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (oracle : Table → Hash)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)

abbrev SetupAt (sz : Sizes) := Data → Cursor (Owner m) (Book m) →
    (Owner m × Coord → Finset Label) → Service sz (Owner m × Coord) × PublicKey

variable (setup : SetupAt m sz)

def baseline : Bottom.Active.Program m (Session sz) := fun e out E =>
  let z := setup e out E
  z.1.machine (compile pg adv tp z.2)

def Miss (T : Table) : Prop :=
  ∃ out, ∃ h : Success m pos key policy T fuel out,
    let w := physicalLayout m pos
    let a := menusAt m pos key policy T fuel out h
    let u := studyAt m pos key policy T fuel out h again fs
    let site := w.build a u
    let z := setup (evidence policy T) out site.excluded
    let x := original site
    let t := compile pg adv tp z.2
    let H := oracle T
    let result := execute H tp (count (after pg sk adv) 0) 0
    evalWithAnswerFn H (pg .keygen sk) = some z.2 ∧
    3 ≤ calls H (pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (pg .sign (sk,msg))) ∧
    (result.1 = true ∧ result.2 ≤ Q) ∧
    (∀ i : Fin (Q-2), real pg sk H z.1 t i.val = (z.1.machine t).run x i.val →
      Correct w a u x pg sk H z.1 t (real pg sk H z.1 t i.val)) ∧
    ((z.1.machine t).run x (Q-2)).1 ≠ (.done true,(Raw.eval H pg sk t).2.2.reverse)

theorem miss_incident (T : Table)
    (bad : Miss m pos key policy fuel again fs pg sk oracle tp adv Q setup T) :
    Incident m pos key policy fuel again fs
      (actions m (baseline m pg tp adv setup) (Q-2)) T := by
  obtain ⟨out,h,kg,floor,low,win,ok,diff⟩ := bad
  refine ⟨out,h,?_⟩
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let p := w.build a u
  let z := setup (evidence policy T) out p.excluded
  exact (transfer w a u (original p) pg sk (oracle T) z.1 tp adv z.2 kg floor low Q win ok).resolve_left diff

private theorem filtered {I : Type} (s : Finset I) (P R : I → Prop)
    [DecidablePred P] [DecidablePred R] (h : ∀ i, P i → R i) :
    (s.filter P).card ≤ (s.filter R).card := by
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1,h i hi.2⟩

theorem miss_bound :
    (((successes m pos key policy fuel).filter
      (Miss m pos key policy fuel again fs pg sk oracle tp adv Q setup)).card : ℚ) ≤
      ((Q-2 : ℕ) * Menu.f) * (successes m pos key policy fuel).card := by
  refine le_trans ?_ (public_bound m pos key policy fuel again fs (baseline m pg tp adv setup) (Q-2))
  apply Nat.cast_le.mpr
  exact filtered _ _ _ (miss_incident m pos key policy fuel again fs pg sk oracle tp adv Q setup)

#print axioms miss_bound
end
end Uniform2754.Compiler
