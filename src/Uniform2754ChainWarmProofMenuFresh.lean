import Uniform2754ChainWarmProofMenuPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Fresh

def Above (x : Tickets) :=
  ∀ n s j, x n s j ≤ (n.choose s * 4^s) * x n 0 j

def Dominated (v : ℕ → Ticket) :=
  ∀ i, (v i).c ≤ 4 * (v i).a ∧ (v i).d ≤ 4 * (v i).b

theorem startZero : Above oneTicket := by
  intro n s j
  by_cases hs : s=0
  · simp [hs]
  simp [oneTicket,hs]

theorem charge {x : Tickets} (a : ℕ) (h : Above x) : Above (chargeN a x) := by
  intro n s j
  unfold chargeN
  exact (Nat.mul_le_mul_left a (h n s j)).trans_eq (by ring)

theorem accumulate {x y : Tickets} (hx : Above x) (hy : Above y) : Above (x+y) := by
  intro n s j
  simp only [Pi.add_apply, mul_add]
  exact Nat.add_le_add (hx n s j) (hy n s j)

theorem aggregate {I : Type} [DecidableEq I] {x : I → Tickets}
    (s : Finset I) (h : ∀ i ∈ s,Above (x i)) : Above (∑ i ∈ s,x i) := by
  induction s using Finset.induction_on with
  | empty => intro n s j;simp
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact accumulate (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem column {x : Tickets} (hx : Above x) (a c : ℕ) (hc : c ≤ 4*a) (n s j : ℕ) :
    a*x n (s+1) j + c*x n s j ≤ ((n+1).choose (s+1)*4^(s+1)) * (a*x n 0 j) := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left a (hx n (s+1) j)) (Nat.mul_le_mul hc (hx n s j))).trans_eq ?_
  rw [Nat.choose_succ_succ,pow_succ]
  ring

theorem pushed {v : ℕ → Ticket} (hv : Dominated v) {x : Tickets} (hx : Above x) :
    Above (push v x) := by
  intro n s j
  cases n with
  | zero => simp [push]
  | succ n =>
    cases s with
    | zero => simp
    | succ s =>
      have h0 := column hx _ _ (hv n).1 n s j
      by_cases hj : j=0
      · simpa [push,hj] using h0
      have h1 := column hx _ _ (hv n).2 n s (j-1)
      simp only [push,if_neg hj, Nat.succ_ne_zero,if_false,
        Nat.succ_sub_one,if_true,add_zero,mul_add]
      rw [add_add_add_comm]
      exact Nat.add_le_add h0 h1

def Preserves (f : NOp) := ∀ x,Above x → Above (f x)

theorem iterated {f : NOp} (h : Preserves f) {x : Tickets} (hx : Above x) (m : ℕ) :
    Above (many f x m) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact h _ ih

theorem cooked (R : Recipe) {V : ℕ → NOp} {x : Tickets}
    (hv : ∀ i,Preserves (V i)) (hx : Above x) (n h k : ℕ) :
    Above (cook R V x n h k) := by
  induction n generalizing h k with
  | zero => exact hx
  | succ n ih =>
    rw [cook]
    by_cases z : k=0
    · simp only [if_pos z];exact hx
    simp only [if_neg z]
    cases R.quote h k with
    | stop => exact hx
    | draw =>
      apply aggregate
      intro i _
      exact charge _ (hv i _ (ih h (k-i)))
    | split c =>
      by_cases e : k ≤ c*h
      · simp only [if_pos e]
        apply aggregate
        intro m _
        apply charge
        apply iterated (hv h)
        split
        · exact hx
        exact ih _ _
      simp only [if_neg e]
      exact hx

#print axioms cooked
open Wide.History2754.Witness.Repeated

theorem uniformSlot (t : Wide.Ticket) : slotUnits 2 t ≤ 4 := by
  unfold slotUnits Partial.firstCharge
  rw [show minimumAge 2 = 9 by decide]
  split
  · decide
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 11-max (1+t.d.val+t.j) 9 ≤ 2 by omega)

theorem extraPrice (A : Finset Wide.Ticket) (b : Bool) :
    0 ≤ fresh A 2 b ∧ fresh A 2 b ≤ 4 * menu A lateUnit b := by
  unfold fresh menu
  rw [mul_sum]
  constructor
  · exact sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (feeNN _ _ _ _)
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast uniformSlot t) (feeNN _ _ _ _)

theorem ceilPrice (a c : ℚ) (hc : 0 ≤ c) (h : c*2048 ≤ 4*a) :
    ⌈|c| * (1024*2048)⌉₊ ≤ 4*⌈|a| * 1024⌉₊ := by
  apply Nat.ceil_le.mpr
  push_cast
  rw [abs_of_nonneg hc]
  linarith [Nat.le_ceil (|a| * 1024),le_abs_self a]

theorem payment (A : Finset Wide.Ticket) (k : ℕ) :
    (cif (endPair 2 k A)).c ≤ 4*(cif (endPair 2 k A)).a ∧
    (cif (endPair 2 k A)).d ≤ 4*(cif (endPair 2 k A)).b := by
  obtain ⟨p,h⟩ := extraPrice A false
  obtain ⟨t,g⟩ := extraPrice A true
  simp only [cif,endPair,padded]
  constructor
  · apply ceilPrice
    · exact le_max_of_le_left (by positivity)
    rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 2048)]
    apply max_le
    · linarith [le_max_left (menu A lateUnit false) (k*menu A lateUnit true)]
    linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k),
      le_max_right (menu A lateUnit false) (k*menu A lateUnit true)]
  apply ceilPrice
  · positivity
  linarith

theorem late (q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Preserves (lateI q big A) := by
  intro x hx
  unfold lateI
  split
  · exact pushed (fun i => payment A _) hx
  intro n s j
  simp

theorem final (q h : ℕ) (v : Mask) (big : Bool) : Above (finalRows q h v big) := by
  have tail (l : List (Fin 4)) : Above (iLayer ceilingDepth
      (fun i => floorDue q (Ordinary2754.cap q) i q) (program q 0).late (program q 0).fuel8
      (later q big) (lateI q big) oneTicket l) := by
    induction l with
    | nil => exact startZero
    | cons i l ih =>
      rw [iLayer]
      exact cooked _ (fun _ => late _ _ _) ih _ _ _
  unfold finalRows
  dsimp only
  cases Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact tail _
  | some i =>
    by_cases g : 2 ≤ i.val ∧ ∀ j,j ∈ v → j=i
    · simp only [if_pos g]
      exact cooked _ (fun _ => late _ _ _) startZero _ _ _
    simp only [if_neg g]
    exact tail _

#print axioms final
