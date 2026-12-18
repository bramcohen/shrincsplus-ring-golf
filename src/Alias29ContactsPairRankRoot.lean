import Alias29ContactsPairRankProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12500

variable (b : ℕ) (t : Quad) (R : ℕ)
def exitSpan (i j : ℕ) :=
  if readily b t j then 2^(3-j+i)*spanCount b t i j else 0
def closeSpan (i : ℕ) := 2^i*spanCount b t i 4*R
def centerDigits :=
  exitSpan b t 0 0 + exitSpan b t 0 1 + exitSpan b t 0 2 + exitSpan b t 0 3 + closeSpan b t R 0

theorem startPay (v : Bool) (j : ℕ) (a : j<4) (h : ∀ i,t i≤cap b+1) :
    sliceNum b .centered none v t R (.plain (.initial j)) = exitSpan b t 0 j := by
  rw [sliceNum,oneFast b t h]
  have z : ¬ (3:ℕ)<j := by omega
  simp [rawNum,band,Status.live,Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
    stayNum,Run.atSlot,Event.live,exitSpan,show j ≠ 4 by omega,z,mul_ite]
  by_cases e : 3=j <;> simp [e,Event.live]
theorem startKeep (v : Bool) (h : ∀ i,t i≤cap b+1) :
    sliceNum b .centered none v t R (.plain (.initial 4)) = closeSpan b t R 0 := by
  rw [sliceNum,oneFast b t h]
  simp [rawNum,band,Status.live,Choice.shape,Choice.radius,Choice.run,Run.wide,Run.atom,Run.streak,
    stayNum,Run.atSlot,Event.live,closeSpan,readily]
theorem centerDigitsEq (u : ℕ) (v : Bool) (h : ∀ i,t i≤cap b+1) :
    booth u b (fun _ => false) .centered none v t R none = centerDigits b t R := by
  have p : menu .centered u b =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  simp only [booth,offers,p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    centerDigits,startKeep b t R v h]
  rw [startPay b t R v 0 (by decide) h,startPay b t R v 1 (by decide) h,startPay b t R v 2 (by decide) h,startPay b t R v 3 (by decide) h]
  simp [add_assoc]
#print axioms centerDigitsEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
