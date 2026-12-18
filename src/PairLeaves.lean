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
theorem shape (x y t : Word) (r s : Fin 4) :
    ∑ l, accepted x y t r s l = shapes x y t r s := by
  have drop (u a b : ℕ) : (u ≤ a ∨ u = 0 ∧ b = 12) ↔ u ≤ a := by omega
  have drop2 (u a b : ℕ) : (u = 0 ∧ b = 12 ∨ u ≤ a) ↔ u ≤ a := by omega
  rw [Fin.sum_univ_four]
  fin_cases r <;> fin_cases s <;>
    norm_num [accepted,three,localTest,agr,Fin.val_ofNat,shapes,drop,drop2,Fin.ext_iff] <;>
    simp only [←and_assoc,add_comm,add_left_comm,add_assoc]
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
