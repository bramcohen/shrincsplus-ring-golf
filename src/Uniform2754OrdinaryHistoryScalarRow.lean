import Uniform2754OrdinaryHistoryArrivalAll
import Alias29PinAllBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
open Contacts Paths Finset Partial Partial.Flex
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]

def terminalAt (n c : ℕ) :=
  ∑ i ∈ range (n-c+1), ((n-c).choose i:ℚ)*((1/256:ℚ)^i*max 0 (table8 c i))

def scalar (n : ℕ) := boundOf (range (n+1)) (terminalAt n)

theorem scalarPos (n : ℕ) : 0 ≤ scalar n := boundPos ..

theorem densityCap (v : Status) : density v ≤ 1/256 := by
  have h : endUnits v ≤ 8 := by
    cases v <;> simp only [endUnits] <;> first | decide | split <;> decide
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℚ) ≤ 2048)).trans
    (by norm_num)

theorem terminalWeight (v : H → Status) (s : Finset H)
    (hs : s ∈ (Flex.others (Flex.normalize ∘ v)).powerset) :
    Flex.weight (fun j => basicWeight (v j) 1) (Flex.normalize ∘ v) s ≤ (1/256:ℚ)^s.card := by
  unfold Flex.weight
  simp only [basicWeight,Bool.false_eq_true,if_false,if_true,prod_const_one,one_mul,mul_one]
  rw [←prod_const]
  refine prod_le_prod (fun j _ => Flex.assignedNN _ (by norm_num)) ?_
  intro j hj
  have e := (mem_filter.mp ((mem_powerset.mp hs) hj)).2
  simp only [Function.comp_apply,normalLive] at e
  simpa only [Flex.assigned,if_neg e,one_mul] using densityCap (v j)

theorem terminalAmount (v : H → Status) :
    Flex.amount (fun j => basicWeight (v j) 1) (Flex.normalize ∘ v) (fun c i => max 0 (table8 c i)) ≤
      scalar (Fintype.card H) := by
  let c := (Flex.centers (Flex.normalize ∘ v)).card
  let L := Flex.others (Flex.normalize ∘ v)
  have e : c+L.card = Fintype.card H := by
    unfold c L Flex.centers Flex.others
    rw [card_filter_add_card_filter_not,card_univ]
  apply le_trans _ (boundGe (range (Fintype.card H+1)) (terminalAt (Fintype.card H))
    (t:=c) (mem_range.mpr (by omega)))
  unfold Flex.amount
  let f := fun i => (1/256:ℚ)^i * max 0 (table8 c i)
  apply le_trans (b:=∑ s ∈ L.powerset,f s.card)
    (sum_le_sum (fun s hs => mul_le_mul_of_nonneg_right (terminalWeight v s hs)
      (le_max_left ..)))
  rw [sum_powerset_apply_card,terminalAt,show Fintype.card H-c=L.card by omega]
  simp only [nsmul_eq_mul,f,le_refl]

variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
  {w : Path} {Z : H → Finset X} {N : H → ℚ} {v : H → Status}

theorem terminalBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,History p key w (Z j) 9 (N j) (v j)) (d : Fin 4) (m : Mask) :
    (∑ a ∈ Fintype.piFinset Z,verifiedSuffix d w m (p ∘ a)) ≤
      (∏ j,N j)*scalar (Fintype.card H) := by
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  apply le_trans _ (mul_le_mul_of_nonneg_left (terminalAmount v) nn)
  rw [←Flex.amountScale]
  have basicAll (j) : Flex.Input p w (Z j) ((Flex.normalize ∘ v) j)
      (Flex.stretch N (fun i => basicWeight (v i) 1) j) := by
    have h := Flex.basic hu hw (old j)
    rw [Wide.normalScale] at h
    exact h
  apply le_trans _ (Flex.finalCost basicAll _ (fun _ _ _ => le_max_right ..))
  apply sum_le_sum
  intro a _
  unfold verifiedSuffix
  split
  · exact suffixEnd (by decide) _ _
  exact Wide.finalNN ..

#print axioms terminalBound
end

open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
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
