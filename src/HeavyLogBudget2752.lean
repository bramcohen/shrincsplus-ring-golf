import HeavyLogOrder2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

def active (D : Finset (Fin n → L)) (i : Fin n) (s : State n L) :=
  ∃ f ∈ D, pre i.val f = s

structure Budget (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) (R A : Finset X)
    (D : Finset (Fin n → L)) where
  p : Fin n ≃ ↥(A ∪ R)
  width : ℕ
  date : Fin n → ℕ
  excluded : Fin n → State n L → Finset L
  deduction : Fin n → ℕ
  exits : Fin n → State n L → L → ℚ
  exitCap : Fin n → ℚ
  hb : ∀ x, 0 ≤ b x
  he : ∀ x y, 0 ≤ e x y
  hx : ∀ i s l, 0 ≤ exits i s l
  fits : ∀ i f, f ∈ D → f i ∉ excluded i (pre i.val f)
  size : ∀ i f, f ∈ D → deduction i ≤ (excluded i (pre i.val f)).card
  total : ∀ i f, f ∈ D → ∑ l, exits i (pre i.val f) l ≤ exitCap i
  budget : ∀ i, max ((Fintype.card L : ℚ)/2048) (Fintype.card L * freshRate width (date i)) +
    exitCap i ≤ b (p i).val + (deduction i : ℚ) / 2048

namespace Budget
variable {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  {D : Finset (Fin n → L)}
variable (a : Budget E b e R A D)

def request (i : Fin n) := (a.p i).val

theorem inj : Function.Injective a.request :=
  fun _ _ h => a.p.injective (Subtype.ext h)

def stamp (x : X) := if h : x ∈ A ∪ R then (a.p.symm ⟨x,h⟩).val else 0

theorem time (i : Fin n) : a.stamp (a.request i) = i.val := by
  rw [stamp,dif_pos (show a.request i ∈ A ∪ R from (a.p i).property)]
  exact congrArg Fin.val (a.p.symm_apply_apply i)

def edge (i : Fin n) (x : X) :=
  if x ∈ A ∧ E x (a.request i) then e x (a.request i) else 0

theorem edge_nn (i : Fin n) (x : X) : 0 ≤ a.edge i x := by
  unfold edge
  split
  · exact a.he _ _
  exact le_rfl

def full (i : Fin n) (s : State n L) (l : L) :=
  labelBudget a.width (a.date i) + a.exits i s l + (recent a.request i s l).elim 0 (a.edge i)

theorem full_nn (i : Fin n) (s : State n L) (l : L) : 0 ≤ a.full i s l := by
  refine add_nonneg (add_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1/2048)
    (le_max_left _ _)) (a.hx i s l)) ?_
  cases recent a.request i s l with
  | none => exact le_rfl
  | some x => exact a.edge_nn i x

end Budget
end Log

#print axioms Log.Budget.inj
#print axioms Log.Budget.time
#print axioms Log.Budget.edge_nn
#print axioms Log.Budget.full_nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
