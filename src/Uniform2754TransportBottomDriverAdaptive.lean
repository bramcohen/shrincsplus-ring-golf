import Uniform2754TransportBottomDriverFair
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset

def action (j : ℕ) :=
  ((install w a u draw (taped s g d)).machine pg).action j
def debit (j : ℕ) :=
  Action.rent w (w.build a u).excluded (action w a u draw s pg g d j)
    (original (w.build a u))

theorem limit (j : ℕ) : debit w a u draw s pg g d j ≤ Menu.Transport.Probe.ceiling := by
  unfold debit Action.rent Menu.Transport.Probe.rent
  split
  · exact le_rfl
  exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le

def phase (n j : ℕ) : Frame (Tape n) where
  alarm t := ∑ k ∈ range j, debit w a u draw s pg g t k
  surv t := survival w a u draw s pg g t j
  interval t := surv_nn w a u draw s pg g t j

def adaptive (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (fair n) x n where
  frame := phase w a u draw s pg g n
  initial := by
    simp only [phase,range_zero,sum_empty]
    exact RootGame.const _ _
  clean := by
    simp [phase,survival,flag,RootGame.const]
  step j hj := {
    g := fun t => debit w a u draw s pg g t j
    h := fun _ => Menu.m
    hidden := fun t => (limit w a u draw s pg g t j).trans Menu.exact_limits.2.2.1
    total := fun t => (add_le_add_left (limit w a u draw s pg g t j) Menu.m).trans
      (Menu.exact_limits.2.2.2.1.trans hx)
    guesses := by
      simp only [phase,sum_range_succ,RootGame.add,add_sub_cancel_left,le_refl]
    outputs := fresh_output w a u draw s pg g ⟨j,hj⟩ }

theorem budget (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    (fair n).ev (fun t =>
      Action.bill w (w.build a u).excluded (fun i : Fin n => action w a u draw s pg g t i.val)
        (original (w.build a u)) + (1-survival w a u draw s pg g t n)) ≤ cost x n := by
  apply (adaptive w a u draw s pg g n x hx).pay lo hi
  intro t
  simp only [adaptive,phase,Action.bill,debit]
  rw [← Fin.sum_univ_eq_sum_range]
#print axioms budget
end
end Uniform2754.Compiler.Tape
