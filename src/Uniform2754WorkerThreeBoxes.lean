import Uniform2754WorkerThreeFees
import Uniform2754OrdinaryHistoryBoxes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.CubicFee
open Contacts Batch Paths Paired Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2754.ThreeCubic
noncomputable section

variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}
    {A : Carrier p k r j s}

/-- Distinct assignments of the marked helpers to prescribed chains.
More than three chains cannot be assigned injectively. -/
def count (A : Carrier p k r j s) : List (Chain A) → ℚ
  | [] => box A.S
  | [x] => ∑ i, box fun h => if h=i then x.W h else A.S h
  | [x,y] => ∑ i, ∑ l, if i ≠ l then
      box fun h => if h=i then x.W h else if h=l then y.W h else A.S h else 0
  | [x,y,z] => ∑ i, ∑ l, ∑ m, if i ≠ l ∧ l ≠ m ∧ i ≠ m then
      box fun h => if h=i then x.W h else if h=l then y.W h else if h=m then z.W h else A.S h
    else 0
  | _ => 0

def allowance (A : Carrier p k r j s) (xs : List (Chain A)) :=
  capacity A * (xs.map Chain.fee).prod

theorem count_le (xs : List (Chain A)) (len : xs.length ≤ 3) :
    count A xs ≤ allowance A xs *
      ((top (far s) (near s) (xs.map fun c => c.goal.age) : ℚ) / 2048^xs.length) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w,ws⟩⟩⟩⟩
  · simp only [count, allowance, List.map_nil, List.prod_nil, mul_one, List.length_nil,
      pow_zero, div_one, top, Nat.cast_one]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => sparseCount (A.old i))
  · simpa [count, allowance] using boxes1 x
  · simpa [count, allowance, mul_assoc] using boxes2 x y
  · simpa [count, allowance, mul_assoc] using boxes3 x y z
  · simp at len
    omega

/-- Symmetry factors are explicit: this bounds counts divided by
the permutations of requests within each window. -/
theorem scheduled {g a b d : ℕ} (h : a+b+d ≤ 3) (xs : List (Chain A))
    (calendar : xs.map (fun x => x.goal.age) = calendarSlots g a b d) :
    count A xs / (a.factorial * b.factorial * d.factorial : ℚ) ≤
      allowance A xs * coefficient (far s) (near s) g a b d := by
  have he := congrArg List.length calendar
  simp [calendarSlots] at he
  have c := count_le xs (by omega)
  rw [calendar, he] at c
  apply (div_le_div_of_nonneg_right c (by positivity :
    (0:ℚ) ≤ a.factorial * b.factorial * d.factorial)).trans_eq
  unfold coefficient
  ring

theorem combined {g a b d : ℕ} (hg : g ≤ 2) (h : a+b+d ≤ 3)
    (car : ∀ s, Carrier p k r j s) (xs : ∀ s, List (Chain (car s)))
    (calendar : ∀ s, (xs s).map (fun x => x.goal.age) = calendarSlots g a b d)
    {M : ℚ} (hm : 0 ≤ M) (cap : ∀ s, allowance (car s) (xs s) ≤ M) :
    (∑ s, count (car s) (xs s) / (a.factorial * b.factorial * d.factorial : ℚ)) ≤
      M * ((coeff g (a+b) d a : ℚ) / 2048^(a+b+d)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (perTerm hg h) hm)
  rw [fees, mul_sum]
  refine sum_le_sum fun s _ => (scheduled h (xs s) (calendar s)).trans ?_
  apply mul_le_mul_of_nonneg_right (cap s)
  unfold coefficient
  positivity

/-- For unordered subsets of the three demand windows, cancellation
against the ordered draws is exact even when a window is too small. -/
theorem subsets {g a b d : ℕ} (hg : g ≤ 2) (h : a+b+d ≤ 3)
    (car : ∀ s, Carrier p k r j s) (xs : ∀ s, List (Chain (car s)))
    (calendar : ∀ s, (xs s).map (fun x => x.goal.age) = calendarSlots g a b d)
    {M : ℚ} (hm : 0 ≤ M) (cap : ∀ s, allowance (car s) (xs s) ≤ M) (B C D : ℕ) :
    (B.choose a : ℚ) * C.choose b * D.choose d * (∑ s, count (car s) (xs s)) ≤
      B.descFactorial a * (C.descFactorial b : ℚ) * D.descFactorial d *
        (M * ((coeff g (a+b) d a : ℚ) / 2048^(a+b+d))) := by
  have hc := combined hg h car xs calendar hm cap
  rw [← sum_div] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity :
    (0:ℚ) ≤ B.descFactorial a * (C.descFactorial b : ℚ) * D.descFactorial d))
  apply le_of_eq
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have ha : (0:ℚ) < a.factorial := by positivity
  have hb : (0:ℚ) < b.factorial := by positivity
  have hd : (0:ℚ) < d.factorial := by positivity
  field_simp

#print axioms subsets
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.CubicFee
