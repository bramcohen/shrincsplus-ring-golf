import Uniform2754TransportBottomDriverScenario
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
variable {I : Type} [Fintype I] (μ : Law I) (z : I → Scenario) (x : ℚ)

structure OtherStep (i : Fin n) (p r : Frame (I × Tape n)) where
  input : I × Tape n → ℚ
  output : I × Tape n → ℚ
  earlier : ∀ k t v, p.surv (k,Function.update t i v) = p.surv (k,t)
  disjoint : ∀ d, (z d.1).localStep d.2 i.val → input d = 0 ∧ output d = 0
  low : ∀ d, input d ≤ floorQ
  both : ∀ d, input d + output d ≤ x
  alarm : (paired μ n).ev r.alarm - (paired μ n).ev p.alarm ≤
    (paired μ n).ev (fun d => (z d.1).charge d.2 i.val + input d)
  external : (paired μ n).ev (fun d =>
    p.surv d - r.surv d - p.surv d * (z d.1).mark d.2 i) ≤
    (paired μ n).ev (fun d => p.surv d * output d)

def merged (hx : Menu.c ≤ x) (i : Fin n) (p r : Frame (I × Tape n))
    (b : OtherStep μ z x i p r) : Step (paired μ n) x p r where
  g d := (z d.1).charge d.2 i.val + b.input d
  h d := (z d.1).cap d.2 i.val + b.output d
  guesses := b.alarm
  hidden d := by
    by_cases h : (z d.1).localStep d.2 i.val
    · rw [(b.disjoint d h).1,add_zero]
      exact Scenario.input_le _ _ _
    rw [((z d.1).other d.2 i h).1,zero_add]
    exact b.low d
  total d := by
    by_cases h : (z d.1).localStep d.2 i.val
    · rw [(b.disjoint d h).1,(b.disjoint d h).2,add_zero,add_zero]
      exact ((z d.1).total_le d.2 i.val).trans hx
    rw [((z d.1).other d.2 i h).1,((z d.1).other d.2 i h).2,zero_add,zero_add]
    exact b.both d
  outputs := by
    have h := b.external
    rw [RootGame.sub,RootGame.sub] at h
    simp only [mul_add,RootGame.add]
    exact (sub_le_iff_le_add'.mp h).trans (add_le_add (shared_rate μ z i p b.earlier) le_rfl)

structure HistoryData (n : ℕ) where
  frame : ℕ → Frame (I × Tape n)
  start : (paired μ n).ev (frame 0).alarm = 0
  initial : (paired μ n).ev (frame 0).surv = 1
  other : ∀ i : Fin n, OtherStep μ z x i (frame i.val) (frame (i.val+1))

def shared (hx : Menu.c ≤ x) (b : HistoryData μ z x n) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (paired μ n) x n :=
  ⟨b.frame,b.start,b.initial,fun i hi => merged μ z x hx ⟨i,hi⟩ _ _ (b.other ⟨i,hi⟩)⟩

theorem combined_cost (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (b : HistoryData μ z x n) (f : I × Tape n → ℚ)
    (terminal : ∀ d, f d ≤ (b.frame n).alarm d + (1 - (b.frame n).surv d)) :
    μ.ev (fun k => (fair n).ev (fun d => f (k,d))) ≤ cost x n := by
  rw [←paired_ev]
  exact (shared μ z x hx b).pay lo hi f terminal

#print axioms combined_cost
end
end Uniform2754.Compiler.Tape
