import Uniform2754HighSourceOrderedEventOrdGuardLog
import Uniform2754HighSourceOrderedEventOrdGuardRelax
import Uniform2754HighSourceOrderedEventOrdGuardParent

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)
variable (k : Fin 3) (x z : Ticket)

abbrev Residual := Bool × Fin 255

def arrivalAtoms (τ : Residual) :=
  (atomSetE (compEnd k x (Event.turn x 44) τ.1 τ.2) (Event.terminal k x)).erase 2

def arrivalLaw (s : Finset (Fin 3)) : ℚ :=
  ((univ.filter (fun τ => arrivalAtoms k x τ = s)).card : ℚ) / 510

theorem arrival_identify (y : Ticket)
    (he : (Event.terminal k y).mid = (Event.terminal k x).mid)
    (hr : ¬ outer (Event.terminal k y) (Event.terminal k x)) :
    relaxed (Event.terminal k y) (Event.terminal k x) =
      arrivalAtoms k x (finalDraw y).2 := by
  let a := compEnd k x (Event.turn x 44) (finalDraw y).2.1 (finalDraw y).2.2
  let b := Event.terminal k x
  have hm : (Event.terminal k y).mid = a.mid := he
  have hv : (Event.terminal k y).v = a.v := rfl
  have hw : (Event.terminal k y).word = a.word := rfl
  change relaxed (Event.terminal k y) b = (atomSetE a b).erase 2
  change ¬ outer (Event.terminal k y) b at hr
  ext i
  fin_cases i <;> simp [relaxed,atomSetE,GuardS,GuardT,End.leaf,End.sib,hm,hv,hw,hr]

def parentEvent (y : Ticket) :=
  kept k x z y ∧ otherParent k x 44 y

theorem parent_draw (τ : LastDraw) :
    probability (fun y => parentEvent k x z y ∧ finalDraw y = τ) =
      probability (parentEvent k x z) / 1020 := by
  apply turns_indep
  intro y w h₁ h₂ h₃
  have hp : past44 y w := ⟨h₁,h₂,h₃⟩
  unfold parentEvent
  rw [kept_iff k x z hp]
  simp only [otherParent,onS,low_site k hp (le_refl 44)]

theorem parent_bound :
    probability (parentEvent k x z) ≤ probability (kept k x z) * (2/2048) :=
  parent_cost k x _ (by decide : 44 < 46)
    (log_exposed k x (fun _ => True) z (fun _ _ _ => Iff.rfl) (by decide))
    ⟨fun _ _ => trivial,fun _ hw _ hy =>
      ⟨trivial,fun i hi => (hy.2.1 i hi).trans (hw.2.1 i hi),
        fun i hi => (hy.2.2 i hi).trans (hw.2.2 i hi)⟩⟩

#print axioms parent_bound
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
