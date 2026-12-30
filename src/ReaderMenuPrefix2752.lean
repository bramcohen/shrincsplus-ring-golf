import ReaderMenuChoice2752
import Uniform2754TransportBottomDriverPublic

/-! PhysicalMenu2752.md, Machines indexed by the hidden table. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account.Request
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550

variable {D S : Type} {sz : Sizes}
  (p : (D → Label) → PublicRun D S)

theorem menu_prefix (x y : D → Label) (j : D) (off : ∀ k, k ≠ j → x k = y k)
    (start : (p y).initial = (p x).initial)
    (grant : ∀ s, (p y).grant s = (p x).grant s)
    (localStep : ∀ m, let s := (p x).run x m
      (p x).merge s j = false →
      (p y).next s.1 (PublicRun.visible x ((p x).merge s)) =
      (p x).next s.1 (PublicRun.visible x ((p x).merge s)))
    (n : ℕ) (hidden : ((p x).run x n).2 j = false) :
    (p y).run y n = (p x).run x n := by
  induction n with
  | zero => simp only [PublicRun.run,start]
  | succ n ih =>
    let s := (p x).run x n
    change (p x).merge s j = false at hidden
    have prev : s.2 j = false := (Bool.or_eq_false_iff.mp hidden).1
    have mask : (p y).merge s = (p x).merge s := by
      unfold PublicRun.merge
      rw [grant]
    have view : PublicRun.visible y ((p x).merge s) =
        PublicRun.visible x ((p x).merge s) := by
      funext i
      by_cases eq : i = j
      · subst i
        simp [PublicRun.visible,hidden]
      · rw [PublicRun.visible,PublicRun.visible,off i eq]
    rw [PublicRun.run,PublicRun.run,ih prev]
    change (p y).step y s = (p x).step x s
    unfold PublicRun.step
    rw [mask,view,localStep n hidden]

theorem stable_run [Fintype D] [DecidableEq D] (E : D → Finset Label)
    (read : (D → Label) → S × (D → Bool) → Request sz D) (n : ℕ)
    (mask : ∀ x ∈ box E, let s := (p x).run x n
      (read x s).active → ∀ j, (read x s).hid (read x s).es j → s.2 j = false)
    (laws : ∀ x ∈ box E, ∀ j, ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) →
      (p y).initial = (p x).initial ∧
      (∀ s, (p y).grant s = (p x).grant s) ∧
      (∀ m, let s := (p x).run x m
       (p x).merge s j = false →
       (p y).next s.1 (PublicRun.visible x ((p x).merge s)) =
       (p x).next s.1 (PublicRun.visible x ((p x).merge s))) ∧
      (∀ s, (read x s).active → (read x s).hid (read x s).es j →
        (read x s).Same (read y s))) :
    Probe.StableAt E (fun x => (read x ((p x).run x n)).probe) := by
  apply stable E (fun x => read x ((p x).run x n))
  intro x hx j active hidden y hy off
  obtain ⟨init,grant,step,inspect⟩ := laws x hx j y hy off
  rw [menu_prefix p x y j off init grant step n (mask x hx active j hidden)]
  exact inspect _ active hidden

#print axioms menu_prefix
#print axioms stable_run
end
end Uniform2754.Compiler.Tape.ReaderService.Account.Request
