import PairPack
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
def accepted (x y t : Word) (r s l : Fin 4) : ℕ :=
  if ∀ d < 3, localTest t x l.val r.val d ∨ localTest t y l.val s.val d then 1 else 0
def shapes (x y t : Word) (r s : Fin 4) :=
  let a := t.getD 0 0 ≤ x.getD 0 0 ∨ t.getD 0 0 ≤ y.getD 0 0
  let b := t.getD 1 0 ≤ x.getD 1 0
  let B := t.getD 1 0 ≤ y.getD 1 0
  let c := t.getD 2 0 ≤ x.getD 2 0
  let C := t.getD 2 0 ≤ y.getD 2 0
  let d := t.getD 2 0 = 0 ∧ x.getD 1 0 = 12
  let D := t.getD 2 0 = 0 ∧ y.getD 1 0 = 12
  if r=s then (if a ∧ (b ∨ B) ∧ (c ∨ C) then 1 else 0) + (if a ∧ (d ∨ D) then 1 else 0)
  else if r.val/2=s.val/2 then (if a ∧ (c ∨ D) then 1 else 0) + (if a ∧ (C ∨ d) then 1 else 0)
  else (if b ∧ c then 1 else 0) + (if d then 1 else 0) + (if B ∧ C then 1 else 0) + (if D then 1 else 0)
theorem three (p : ℕ → Prop) : (∀ d < 3, p d) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h; exact ⟨h _ (by decide),h _ (by decide),h _ (by decide)⟩
  · rintro ⟨a,b,c⟩ d hd; interval_cases d <;> assumption

/-- Relative to the tested leaf, the other leaf is the same, its sibling,
or in the opposite half. Use 0 as the tested leaf in all three cases. -/
private def leafClass (l r : Fin 4) : ℕ :=
  if l = r then 0 else if l.val / 2 = r.val / 2 then 1 else 2

private theorem agr_class : ∀ l r : Fin 4, ∀ d < 4,
    agr 2 d l.val r.val ↔ agr 2 d 0 (leafClass l r) := by decide +kernel

private theorem test_class (t x : Word) (l r : Fin 4) (d : ℕ) (hd : d < 3) :
    localTest t x l.val r.val d ↔ localTest t x 0 (leafClass l r) d := by
  unfold localTest
  rw [agr_class l r d (by omega), agr_class l r (d+1) (by omega),
    agr_class l r 1 (by decide)]

/-- Enumerate only the indices here, before expanding any word tests. -/
private theorem sum_leaf_classes (f : ℕ → ℕ → ℕ) (r s : Fin 4) :
    (∑ l : Fin 4, f (leafClass l r) (leafClass l s)) =
      if r = s then f 0 0 + f 1 1 + f 2 2 + f 2 2
      else if r.val / 2 = s.val / 2 then f 0 1 + f 1 0 + f 2 2 + f 2 2
      else f 0 2 + f 1 2 + f 2 0 + f 2 1 := by
  rw [Fin.sum_univ_four]
  fin_cases r <;> fin_cases s <;>
    norm_num [leafClass, Fin.ext_iff, Fin.val_ofNat] <;> ac_rfl

theorem shape (x y t : Word) (r s : Fin 4) :
    ∑ l, accepted x y t r s l = shapes x y t r s := by
  have drop (u a b : ℕ) : (u ≤ a ∨ u = 0 ∧ b = 12) ↔ u ≤ a := by omega
  have drop2 (u a b : ℕ) : (u = 0 ∧ b = 12 ∨ u ≤ a) ↔ u ≤ a := by omega
  let f (u v : ℕ) : ℕ :=
    if ∀ d < 3, localTest t x 0 u d ∨ localTest t y 0 v d then 1 else 0
  have eval (l : Fin 4) : accepted x y t r s l = f (leafClass l r) (leafClass l s) := by
    have key : (∀ d < 3, localTest t x l.val r.val d ∨ localTest t y l.val s.val d) ↔
        (∀ d < 3, localTest t x 0 (leafClass l r) d ∨ localTest t y 0 (leafClass l s) d) := by
      constructor
      · intro h d hd
        exact Or.imp (test_class t x l r d hd).mp (test_class t y l s d hd).mp (h d hd)
      · intro h d hd
        exact Or.imp (test_class t x l r d hd).mpr (test_class t y l s d hd).mpr (h d hd)
    unfold accepted f
    by_cases h : ∀ d < 3, localTest t x l.val r.val d ∨ localTest t y l.val s.val d
    · rw [if_pos h, if_pos (key.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]
  simp_rw [eval]
  rw [sum_leaf_classes]
  norm_num [f, three, localTest, agr, shapes, drop, drop2] <;>
    simp only [← and_assoc, or_comm, add_comm, add_left_comm, add_assoc]
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
