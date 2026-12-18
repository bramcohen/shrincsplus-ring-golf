import Uniform2754TransportReads
namespace Uniform2754.Menu.Transport
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550
variable {I K S : Type} [DecidableEq K]

theorem lookup_old (key : I → K) (i : I) (xs : List I) {j : I}
    (h : lookup key i xs = some j) : j ∈ xs := by
  induction xs with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    rw [lookup] at h
    split at h
    · simp [Option.some.inj h]
    · exact List.mem_cons_of_mem x (ih h)

theorem keeps (c : Control I S) (key : I → K) (v : I → Option Label)
    (n : ℕ) (s : S) (xs : List I) : xs ⊆ (run c key v n s xs).2 := by
  induction n generalizing s xs with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [run]
    cases c.next s with
    | none => exact List.Subset.refl _
    | some i =>
      refine List.Subset.trans ?_ (ih _ _)
      split
      · exact List.Subset.refl _
      · exact fun _ h => List.mem_append_left _ h

theorem on_read (c : Control I S) (key : I → K) {v w : I → Option Label}
    (n : ℕ) (s : S) (xs : List I)
    (h : ∀ i ∈ (run c key v n s xs).2, v i = w i) :
    run c key v n s xs = run c key w n s xs := by
  induction n generalizing s xs with
  | zero => rfl
  | succ n ih =>
    rw [run] at h
    rw [run,run]
    cases hn : c.next s with
    | none => rfl
    | some i =>
      simp only [hn] at h
      have old : (lookup key i xs).getD i ∈
          (if (lookup key i xs).isSome then xs else xs ++ [i]) := by
        cases e : lookup key i xs with
        | none => simp
        | some j => simpa using lookup_old key i xs e
      have he := h _ (keeps c key v n _ _ old)
      simp only [←he]
      exact ih _ _ h

abbrev Cell := Fin (2^512)
namespace Prefix
variable {D : Type} (t : Prefix D I S)
def cell (x : D → Menu.Label) (r : Read I) : Cell :=
  ⟨t.keys x r, by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩

theorem used_table (x : D → Menu.Label) (a : Cell → Answer)
    (mask : Read I → Menu.Label → Option Menu.Label)
    (consistent : ∀ i ∈ (t.trace x).2, t.visible x i = mask i (label (a (t.cell x i)))) :
    (((fetch t.ctrl (t.cell x) mask).histories a t.fuel (t.start,[])).card : ℚ) /
      Fintype.card (Cell → Answer) =
      ∏ k ∈ keysOf (t.cell x) (t.trace x).2, mass (label (a k)) := by
  have same : Same (t.keys x) (t.cell x) := fun i j => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have e : t.trace x = run t.ctrl (t.cell x) (t.visible x) t.fuel t.start [] :=
    run_eq same t.ctrl (fun _ => rfl) _ _ _
  rw [e] at consistent ⊢
  rw [on_read t.ctrl (t.cell x) (w:=visibleAt (t.cell x) mask a) _ _ _ consistent]
  exact memo_probability _ _ _ _ _ _
#print axioms used_table
end Prefix
end
end Uniform2754.Menu.Transport
