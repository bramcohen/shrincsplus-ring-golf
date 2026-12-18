import Uniform2754TransportBottomDriverScreen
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

open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
structure Scenario where
  K : Type
  A : Type
  sz : Sizes
  w : Layout K
  a : K → Accepted
  u : Setup K A
  draw : Layout.Output K → Label → Menu.Extra
  s : Service sz (K × Coord)
  pg : Raw sz Bool

namespace Scenario
variable (z : Scenario) (d : Tape n) (j : ℕ)
def charge := debit z.w z.a z.u z.draw z.s z.pg (gate z.w) d j
def cap := outputCap z.w z.a z.u z.draw z.s z.pg d j
def mark (i : Fin n) := flag (strike z.w z.a z.u z.draw z.s z.pg (gate z.w) d i)
def localStep := screen z.w z.a z.u z.draw z.s z.pg d j
theorem input_le : z.charge d j ≤ floorQ :=
  (limit _ _ _ _ _ _ _ _ _).trans Menu.exact_limits.2.2.1
theorem total_le : z.charge d j + z.cap d j ≤ Menu.c := by
  have h : z.cap d j ≤ Menu.m := by
    unfold cap outputCap flag
    split
    · rw [one_mul]
    rw [zero_mul]
    exact Menu.exact_limits.1
  exact (add_le_add (limit z.w z.a z.u z.draw z.s z.pg (gate z.w) d j) h).trans
    Menu.exact_limits.2.2.2.1
theorem other (i : Fin n) (h : ¬z.localStep d i.val) :
    z.charge d i.val = 0 ∧ z.cap d i.val = 0 := by
  refine ⟨debit_off z.w z.a z.u z.draw z.s z.pg d i h,?_⟩
  unfold cap outputCap flag
  unfold localStep at h
  rw [if_neg h,zero_mul]
end Scenario

variable {I : Type} [Fintype I] (μ : Law I)

def paired (n : ℕ) : Law (I × Tape n) :=
  ⟨fun p => μ.1 p.1 * (fair n).1 p.2,
    fun p => mul_nonneg (μ.2 _) ((fair n).2 _),by
      rw [Fintype.sum_prod_type]
      simp only [←mul_sum,(fair n).3,mul_one,μ.3]⟩

theorem paired_ev (r : I × Tape n → ℚ) :
    (paired μ n).ev r = μ.ev (fun k => (fair n).ev (fun t => r (k,t))) := by
  simp only [Law.ev,paired,Fintype.sum_prod_type,mul_sum,mul_assoc]

variable (z : I → Scenario)
theorem shared_rate (i : Fin n) (p : Frame (I × Tape n))
    (before : ∀ k t v, p.surv (k,Function.update t i v) = p.surv (k,t)) :
    (paired μ n).ev (fun d => p.surv d * (z d.1).mark d.2 i) ≤
    (paired μ n).ev (fun d => p.surv d * (z d.1).cap d.2 i.val) := by
  rw [paired_ev,paired_ev]
  apply RootGame.mono
  intro k
  exact screened_loss (z k).w (z k).a (z k).u (z k).draw (z k).s (z k).pg i
    (fun t => p.surv (k,t)) (fun t => (p.interval _).1) (before k)

#print axioms shared_rate
end
end Uniform2754.Compiler.Tape
