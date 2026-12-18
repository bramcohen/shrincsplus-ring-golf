import Uniform2754OrdinaryHistoryScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def capped (C : RowCost H) : RowCost H :=
  fun m g r b => min (C m g r b) (scalar (Fintype.card H))

theorem capRows {k : Fin 3} {n : ℕ} {d : Fin 4} {C : RowCost (Fin n)}
    (low : RowBound k n d C) : RowBound k n d (capped C) := by
  intro c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz nx
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (nx j))
  unfold capped
  rw [mul_min_of_nonneg _ _ nn]
  exact le_min (low c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz nx)
    (terminalBound hu hw nx d m)

omit [DecidableEq H] in
theorem cappedLow (p : ∀ m g r b,0 ≤ C m g r b) :
    ∀ m g r b,0 ≤ capped C m g r b := by
  intro m g r b
  exact le_min (p ..) (scalarPos _)

theorem totalCap (hu : Width u) (h : domain 8 g) (hq : Fintype.card H ≤ 28)
    {F : (H → Run) → ℚ} (cap : ∀ r ∈ available u 8 g,F r ≤ scalar (Fintype.card H)) :
    totalFee u 8 g F ≤ 3*scalar (Fintype.card H) := by
  apply (plainBound (k:=0) hu h (z:=1) (by norm_num) (scalarPos _) cap).trans
  have e : (1+(1:ℚ)/32)^Fintype.card H ≤ 3 :=
    (pow_le_pow_right₀ (by norm_num) hq).trans (by norm_num)
  have p : plainKeep u 8 0 g F = 0 := by simp [plainKeep]
  rw [p,zero_add,pow_zero,div_one,mul_comm]
  exact mul_le_mul_of_nonneg_right e (scalarPos _)

def scalarLast (u k : ℕ) (z : ℚ) (C : RowCost H) : Strategy H :=
  fun m g r =>
    let v := afterwards 7 g defer r
    let F := capped C m g r
    let B := scalar (Fintype.card H)
    min (3*B) (plainKeep u 8 k v F + B / z^k * (1+z/32)^Fintype.card H)

theorem scalarLastBound (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (a : Labeling l H) (i : Choices g u 7 f (role a)) :
    costRows u (capped C) m g (picked i) ≤ scalarLast u k z C m g (picked i) :=
  le_min (totalCap hu (next h i) hq (fun _ _ => min_le_right ..))
    (plainBound hu (next h i) hz (scalarPos _) (fun _ _ => min_le_right ..))

#print axioms capRows
#print axioms scalarLastBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
