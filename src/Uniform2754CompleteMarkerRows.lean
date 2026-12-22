import Uniform2754CompleteMarkerUnits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

namespace MarkerExpr
open _root_.Uniform2754

def termPay (U : ℕ) (E : MarkerTest) (t : MarkerRaw.Term) :=
  (t.weight : ℚ) / U * E t.marks t.late t.returns

def rowPay (U : ℕ) (P : MarkerRaw.Row) (E : MarkerTest) :=
  (P.map (termPay U E)).sum

theorem row_nn (U : ℕ) (P : MarkerRaw.Row) (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) :
    0 ≤ rowPay U P E := by
  unfold rowPay
  induction P with
  | nil => simp
  | cons t P ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (by positivity) (nn _ _ _)) ih

theorem row_append (U : ℕ) (P Q : MarkerRaw.Row) (E : MarkerTest) :
    rowPay U (P ++ Q) E = rowPay U P E + rowPay U Q E := by
  simp [rowPay]

theorem row_collect {I : Type} (U : ℕ) (xs : List I) (P : I → MarkerRaw.Row) (E : MarkerTest) :
    rowPay U (xs.flatMap P) E = (xs.map fun i => rowPay U (P i) E).sum := by
  induction xs with
  | nil => simp [rowPay]
  | cons i xs ih => rw [List.flatMap_cons,row_append,ih,List.map_cons,List.sum_cons]

theorem up_bound (a b : ℕ) (hb : 0 < b) : (a : ℚ) / b ≤ MarkerRaw.up a b := by
  have h := Nat.mod_add_div (a+b-1) b
  have k := Nat.mod_lt (a+b-1) hb
  rw [div_le_iff₀ (by positivity),mul_comm]
  unfold MarkerRaw.up
  exact_mod_cast (show a ≤ b * ((a+b-1)/b) by omega)

theorem shift_term (U j l y a b : ℕ) (hb : 0 < b)
    (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) (t : MarkerRaw.Term) :
    (a : ℚ) / b * termPay U (shiftCounts E j l y) t ≤
      termPay U E (MarkerRaw.shift j l y a b t) := by
  simp only [termPay,shiftCounts,MarkerRaw.shift]
  rw [← mul_assoc,div_mul_div_comm,←div_div,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (up_bound _ _ hb) (Nat.cast_nonneg _)) (nn _ _ _)

theorem shift_row (U j l y a b : ℕ) (hb : 0 < b)
    (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) (P : MarkerRaw.Row) :
    (a : ℚ) / b * rowPay U P (shiftCounts E j l y) ≤
      rowPay U (P.map (MarkerRaw.shift j l y a b)) E := by
  unfold rowPay
  induction P with
  | nil => simp
  | cons t P ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (shift_term _ _ _ _ _ _ hb E nn t) ih

#print axioms shift_row

end MarkerExpr

namespace MarkerExpr
open _root_.Uniform2754

def Encloses (U : ℕ) (P : MarkerRaw.Row) (x : MarkerExpr) :=
  ∀ E : MarkerTest, (∀ j l r, 0 ≤ E j l r) → x.run E ≤ rowPay U P E

theorem encloses_unit {U : ℕ} (hu : 0 < U) :
    Encloses U [⟨0,0,0,U⟩] .unit := by
  intro E _
  simp [run,rowPay,termPay,ne_of_gt hu]

theorem encloses_zero (U : ℕ) : Encloses U [] .zero := by
  intro E _
  simp [run,rowPay]

theorem Encloses.add {U : ℕ} {P Q : MarkerRaw.Row} {x y : MarkerExpr}
    (h : Encloses U P x) (k : Encloses U Q y) : Encloses U (P ++ Q) (.plus x y) := by
  intro E nn
  rw [run,row_append]
  exact add_le_add (h E nn) (k E nn)

theorem Encloses.scale_by {U a b : ℕ} {P : MarkerRaw.Row} {x : MarkerExpr}
    (h : Encloses U P x) (hb : 0 < b) :
    Encloses U (MarkerRaw.scaleRow a b P) (.scale ((a:ℚ)/b) x) := by
  intro E nn
  rw [run]
  refine (mul_le_mul_of_nonneg_left (h E nn) (by positivity : 0 ≤ (a:ℚ)/b)).trans ?_
  have hz : shiftCounts E 0 0 0 = E := by funext j l y; simp [shiftCounts]
  simpa only [hz,MarkerRaw.scaleRow] using shift_row U 0 0 0 a b hb E nn P

theorem encloses_branch {U : ℕ} {S : Finset ℕ} {P : ℕ → MarkerRaw.Row} {x : ℕ → MarkerExpr}
    {ks : List ℕ} (nd : ks.Nodup) (set_eq : ks.toFinset = S)
    (h : ∀ k ∈ S, Encloses U (P k) (x k)) : Encloses U (ks.flatMap P) (.branch S x) := by
  intro E nn
  rw [run,row_collect,← List.sum_toFinset _ nd,set_eq]
  exact sum_le_sum fun k hk => h k hk E nn

theorem Encloses.group_by {U : ℕ} {P : MarkerRaw.Row} {x : MarkerExpr}
    (h : Encloses U P x) (v : Visit) (m : ℕ) :
    Encloses U (MarkerRaw.groupRow v.date v.grade (lateMarks v m) m P) (.group v m x) := by
  intro E nn
  have inj : Function.Injective (splitPair v m) := by
    intro a b e
    simp [splitPair] at e
    exact e.1
  change (∑ xs ∈ (range (m+1)).image (splitPair v m), pairCharge v xs *
    x.run (offsetTest E xs)) ≤ _
  rw [sum_image inj.injOn,MarkerRaw.groupRow,row_collect,←List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine sum_le_sum fun r hr => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [offset_eq v m r le,←fraction_eq v m r le]
  refine (mul_le_mul_of_nonneg_left (h _ (fun _ _ _ => nn _ _ _)) (by positivity)).trans ?_
  exact shift_row _ _ _ _ _ _ (bottom_pos m r) E nn P

#print axioms Encloses.group_by

end MarkerExpr

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
