import Uniform2752CoupledMiddle

/-! PhysicalMenu2752.md, Machines indexed by the hidden table. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Calls.Wire (Ring)
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550

theorem paired_scan {α β : Type} (p q : α → Bool) (out : α → β)
    {xs ys : List α} (pairing : List.Forall₂
      (fun a b => p a = q b ∧ (p a = true → out a = out b)) xs ys) :
    (xs.find? p).map out = (ys.find? q).map out := by
  induction pairing with
  | nil => rfl
  | @cons a b xs ys h _ ih =>
    rw [List.find?_cons,List.find?_cons,← h.1]
    cases e : p a with
    | false => exact ih
    | true => exact congrArg some (h.2 e)

theorem MData.ans_replay {sz : Sizes} {D : Type} (M N : MData D)
    (hid : History sz → D → Prop) (es : History sz) (r : Ring) (j : D)
    (hidden : hid es j) (off : ∀ k, k ≠ j → M.val k = N.val k)
    (kind : M.kind r = N.kind r)
    (pairs : List.Forall₂ (fun (a b : List (Src D) × BitVec 256) => a.1 = b.1 ∧ (¬ Skipped hid es a → a.2 = b.2))
      (M.cands r) (N.cands r)) :
    M.ans hid es r = N.ans hid es r := by
  unfold MData.ans MData.pick
  apply paired_scan
  revert pairs
  generalize M.cands r = as₀
  generalize N.cands r = bs₀
  intro pairs
  induction pairs with
  | nil => exact .nil
  | @cons a b xs ys h _ ih =>
    refine .cons ?_ ih
    have skip : Skipped hid es a ↔ Skipped hid es b := by
      unfold Skipped
      rw [h.1]
    by_cases s : Skipped hid es a
    · simp [s,skip.mp s]
    have vals : a.1.map M.srcVal = a.1.map N.srcVal := by
      apply List.map_congr_left
      intro t ht
      cases t with
      | fixed => rfl
      | var k =>
        have ne : k ≠ j := by
          intro eq
          subst k
          exact s ⟨j,ht,hidden⟩
        exact off k ne
    have matchEq : M.Match r a ↔ N.Match r b := by
      unfold MData.Match MData.ops
      rw [vals,h.1,kind]
    refine ⟨?_,fun _ => h.2 s⟩
    exact decide_eq_decide.mpr (and_congr matchEq (not_congr skip))

#print axioms paired_scan
#print axioms MData.ans_replay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
