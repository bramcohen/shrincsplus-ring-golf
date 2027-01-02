import Uniform2754OutsideTripleInteriorCell
import Uniform2754OutsideTripleInteriorDigits
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

def projected (G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ) (w : Fin 28 → ℚ)
    (j : Fin 44) : Rates := fun k i =>
  if inRange j ∧ 4 ≤ i.val+1 then
    w i * interiorMean k (i.val+1) (G j k i) else 0

/-- Replace the full interior minor + long + gap split in one step.
The outer edge charge is unchanged. -/
theorem interiorTotal {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ} {w : Fin 28 → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (InteriorCell j.val k (i.val+1) (G j k i) (w i))) :
    totalResidual ≤ (∑ j, tableCost (projected G w j)) + outsideEdge := by
  unfold totalResidual outsideEdge
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←tablePlus]
  apply tableMono
  intro k i
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside; unfold edge;omega
    have ht : j.val ≤ 34 := inside.2.trans (by decide)
    by_cases large : 4 ≤ i.val+1
    · obtain ⟨H⟩ := cells j inside k i large
      simp only [residual,projected,edgeRow,inside,large,no,true_and,false_and,if_false,
        if_true,if_neg (show ¬i.val+1 ≤ 2 by omega),add_zero]
      exact interiorCell H ht (by omega)
    simp only [residual,projected,edgeRow,inside,large,no,true_and,false_and,if_false,if_true,
      add_zero]
    split
    · exact le_rfl
    exact interiorTiny ht (by omega) k
  have edgeIff : edge j ↔ ¬covers j := by
    unfold edge covers; unfold inRange at inside; omega
  by_cases small : i.val+1 ≤ 2
  · simp [residual,projected,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [residual,projected,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

/-- Only the depth-dependent upper caps are required. -/
def chainFee (n : ℕ) (α : ℕ → ℚ) (d b p : ℕ) :=
  ∑ j ∈ range (n-d+1), if 4 ≤ d+j then
    (pathCount j b p:ℚ) * ∏ i ∈ range j, α (d+i) else 0

variable {n : ℕ} {α : ℕ → ℚ}

theorem chainStep (hn : n ≤ 28) (pos : ∀ i, 0 ≤ α i) {d b : ℕ}
    (hd : d<n) (hb : b<62) (p : ℕ) :
    (∑ e ∈ wholeCandidates b p, chainFee n α (d+1) (wholeJump e) (b+1) * α d)
      ≤ chainFee n α d b p := by
  unfold chainFee
  simp_rw [sum_mul]
  rw [sum_comm,show n-d+1 = (n-(d+1)+1)+1 by omega,sum_range_succ' _ (n-(d+1)+1)]
  simp only [pathZero,if_neg (show ¬62 ≤ b by omega),Nat.cast_zero,zero_mul,ite_self,add_zero]
  apply sum_le_sum
  intro j hj
  have lim := mem_range.mp hj
  rw [show d+(j+1)=d+1+j by omega,prod_range_succ' _ j]
  by_cases z : 4 ≤ d+1+j
  · have align : (∏ i ∈ range j, α (d+(i+1))) = ∏ i ∈ range j, α (d+1+i) := by
      apply prod_congr rfl
      intro i _
      rw [show d+(i+1)=d+1+i by omega]
    simp only [if_pos z]
    rw [←sum_mul,←sum_mul,align,add_zero]
    have h : (∑ e ∈ wholeCandidates b p, (pathCount j (wholeJump e) (b+1):ℚ)) ≤
        pathCount (j+1) b p := by exact_mod_cast pathStep hb (show j<28 by omega) p
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h
      (mul_nonneg (prod_nonneg fun i (_ : i ∈ range j) => pos (d+1+i)) (pos d))
  simp [z]

def chainTable (hn : n ≤ 28) (pos : ∀ i, 0 ≤ α i) :
    InteriorTable n (fun d _ => α d) where
  price := chainFee n α
  nn := by
    intro d b p
    exact sum_nonneg (fun _ _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun _ _ => pos _)) le_rfl)
  close := by
    intro d b p hd hl hb
    unfold chainFee
    apply le_trans _ (single_le_sum (fun j _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun _ _ => pos _)) le_rfl) (mem_range.mpr (show 0<n-d+1 by omega)))
    simp [pathZero,hb,hl]
  step := fun _ _ p hd hb _ => chainStep hn pos hd hb p

/-- Extension multiplier, normalized to the sum of three equal ordered quotes.
The caps on the first three choices are left symbolic and need not equal q/2048. -/
def extraFactor (n : ℕ) (α : ℕ → ℚ) :=
  (∑ j ∈ range (n-3+1), if 1 ≤ j then
      (pathCount (j+3) 0 0:ℚ) * ∏ i ∈ range j, α (3+i) else 0) / 3

theorem factorFee (hn : 3 ≤ n) (α : ℕ → ℚ) :
    chainFee n α 0 0 0 = extraFactor n α * (3 * (α 0 * α 1 * α 2)) := by
  unfold chainFee extraFactor
  simp only [Nat.sub_zero,zero_add]
  rw [show n+1 = (n-3+1)+1+1+1 by omega,sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [show ¬4 ≤ 0 by decide,show ¬4 ≤ 1 by decide,show ¬4 ≤ 2 by decide,
    if_false,add_zero]
  rw [show ∀ x : ℚ, x / 3 * (3 * (α 0 * α 1 * α 2)) = x * (α 0 * α 1 * α 2)
    by intro x;ring,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [show j+1+1+1 = j+3 by omega,show (4 ≤ j+3) ↔ (1 ≤ j) by omega]
  split
  · rw [show j+3=3+j by omega,prod_range_add,prod_range_succ,prod_range_succ,
        prod_range_succ,range_zero,prod_empty]
    rw [add_comm 3 j]
    ring
  simp
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {α : ℕ → ℚ}

/-- Permit different sites and helper-specific rate caps. Only the total
over still available labels must satisfy the depth-dependent charge. -/
def localInterior {W : Bucket n → ℚ} (nn : ∀ a, 0 ≤ W a)
    (rates : ∀ {S L}, Available S L → ∀ e ∈ tokens,
      ∃ p : Fin n → ℚ, (∑ i ∈ S, p i) ≤ α L.length ∧
      ∀ i ∈ S, Local k t r W i e (p i)) :
    InteriorBudget k t r W (fun d _ => α d) where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he := by
    obtain ⟨p,bnd,rate⟩ := rates ok e he
    apply le_trans (sum_le_sum fun i hi => localized ok hi (rate i hi))
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right bnd (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

/-- The three-assignment normalization is a common upper quote. -/
structure CommonQuote (t : ℕ) (k : Fin 3) (n : ℕ) (α : ℕ → ℚ) (G : Ticket → ℚ) where
  W : Ticket → Bucket n → ℚ
  nn : ∀ r a, 0 ≤ W r a
  paid : ∀ r a, rest t k n a r → 1 ≤ W r a
  budget : ∀ r, InteriorBudget k t r (W r) (fun d _ => α d)
  major : ∀ r, 3 * (α 0 * α 1 * α 2) * (budget r).C [] ≤ G r

theorem extraNonneg (n : ℕ) (pos : ∀ i, 0 ≤ α i) : 0 ≤ extraFactor n α :=
  div_nonneg (sum_nonneg fun _ _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun _ _ => pos _)) le_rfl) (by norm_num)

def commonCell {G : Ticket → ℚ} (Q : CommonQuote t k n α G)
    (hn : n ≤ 28) (hl : 3 ≤ n) (pos : ∀ i, 0 ≤ α i) :
    InteriorCell t k n G (extraFactor n α) where
  W := Q.W
  nn := Q.nn
  paid := Q.paid
  rate := fun _ d _ => α d
  P := Q.budget
  T := fun _ => chainTable hn pos
  quote r := by
    change chainFee n α 0 0 0 * (Q.budget r).C [] ≤ _
    rw [factorFee hl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Q.major r) (extraNonneg n pos)

theorem commonResidual {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (rate : Fin 28 → ℕ → ℚ) (pos : ∀ i d, 0 ≤ rate i d)
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (rate i) (G j k i))) :
    totalResidual ≤
      (∑ j,tableCost (projected G (fun i => extraFactor (i.val+1) (rate i)) j)) + outsideEdge := by
  apply interiorTotal
  intro j h k i hi
  obtain ⟨Q⟩ := cells j h k i hi
  exact ⟨commonCell Q (by omega) (by omega) (pos i)⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
