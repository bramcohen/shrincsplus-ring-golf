import Uniform2754OrdinaryHistoryProbeProduct
import Uniform2754OrdinaryHistoryProbeGatePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Panel
abbrev Mask := Fin 4 → Prop

variable {A : Type} [Fintype A]
def finished (bad : Fin 4 → Prop) (x : Mask) := ∀ d,x d ↔ ¬bad d
def joinMask (x y : Mask) := fun d => x d ∨ y d

def iterate (bad : Fin 4 → Prop) :
    (n : ℕ) → (Fin n → A → Mask) → Mask → ℚ
  | 0,_,x => Masks.ind (finished bad x)
  | n+1,f,x => avg fun a =>
      iterate bad n (fun h => f h.succ) (joinMask x (f 0 a))

theorem foldMasks (bad : Fin 4 → Prop) (n : ℕ) (f : Fin n → A → Mask) (x : Mask) :
    iterate bad n f x =
    avg (fun y : Fin n → A => Masks.ind (finished bad (fun d => x d ∨ ∃ h,f h (y h) d))) := by
  induction n generalizing x with
  | zero =>
    have e (y : Fin 0 → A) : (fun d => x d ∨ ∃ h,f h (y h) d) = x := by
      funext d
      simp
    simp_rw [e,iterate,avgConst]
  | succ n ih =>
    rw [iterate,avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm,avgProd]
    apply congrArg avg
    funext a
    rw [ih]
    apply congrArg avg
    funext y
    simp only [Equiv.symm_symm,Fin.consEquiv_apply,Fin.exists_fin_succ,Fin.cons_zero,
      Fin.cons_succ,joinMask,or_assoc]

end Panel

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n) (i : Fin 11)
def winMask (target : Fin (radix i.val)) (h : Fin n) (z : Fin (radix i.val)) : Panel.Mask :=
  fun d => eligible k a (slotTime i d) h ∧ digitAt _ target (slotTime i d) ≤ digitAt _ z (slotTime i d)

def byMasks :=
  avg fun target => Panel.iterate (fun d => slotTime i d=j) n (winMask k a i target)
    (fun d => inherited k j a (slotTime i d))

theorem byMasksEq : rankFactor k j a i = byMasks k j a i := by
  unfold rankFactor byMasks
  rw [avgProd,Paired.swapAvg]
  apply congrArg avg
  funext target
  rw [Panel.foldMasks]
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro d
  simp only [Panel.finished,atSlot,localWin,winMask]
  by_cases e : slotTime i d=j <;> simp [e]

#print axioms byMasksEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
