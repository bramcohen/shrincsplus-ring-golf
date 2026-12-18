import Uniform2754ChainWarmProofBulk
import Uniform2754ChainWarmProofMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk

def upperCell (p y s r f g : ℕ) :=
  if p < 2 then 0 else
  loop (fun a => loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket 3 a (upF f a h) * h.choose r) *
      (raiseTicket 3 e (upG g s e j) * (e-s).descFactorial r)
    else 0) (a+1)) 4

theorem upperCellBound {p y s r count lim : ℕ} {d : Fin 4} {m w : Mask}
    (budget : p+s ≤ 3) (hc : count ≤ 3) (fm : Front d m) (gm : 2 ≤ p → Rear (lateClass w lim) w) :
    sparseCell 3 p y s r .short (frontRow 3 d count m false)
      (backRow 3 (lateClass w lim) w false s) ≤ upperCell p y s r m.card w.card := by
  have front : ∀ a ≤ 3, ∀ h ≤ a,
      frontRow 3 d count m false a h ≤ upF m.card a h :=
    fun a ha h hh => fm ⟨count,by omega⟩ ⟨a,by omega⟩ ⟨h,by omega⟩ hh
  have early : ∀ a < 2, ∀ h ≤ a, frontRow 3 d count m false a h = 0 := by
    intro a ha h hh
    have u := front a (by omega) h hh
    have z : ∀ k : ℕ, upF k a h = 0 := by
      intro k
      interval_cases a <;> unfold upF <;> split <;> first | rfl | omega
    exact Nat.eq_zero_of_le_zero (by rw [z] at u; exact u)
  simp only [sparseCell,upperCell,loopEq]
  split
  · refine le_of_eq ?_
    iterate 2
      apply sum_eq_zero
      intro t ht
      rw [mem_range] at ht
    rename_i a ha
    split
    · rw [early a (by omega) t (by omega)]
      simp [raiseTicket]
    rfl
  iterate 2
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
  rename_i a ha
  split
  · have late : ∀ e ≤ 3, ∀ j ≤ e, s ≤ e →
        backRow 3 (lateClass w lim) w false s e j ≤ upG w.card s e j :=
      fun e he j hj es => gm (by omega) ⟨s,by omega⟩ ⟨e,by omega⟩ ⟨j,by omega⟩ es hj
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (front a (by omega) t (by omega)))
      unfold leftWeight
      split <;> simp
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (late _ (by omega) _ (by omega) (by omega)))
    unfold rightWeight
    split <;> simp
  exact le_rfl

#print axioms upperCellBound

open PhysicalSum.ChainRim (broadCost sleepingNN)

def accum (f : ℕ → ℚ) : ℕ → ℚ
 | 0 => 0
 | n+1 => accum f n + f n

theorem accumEq (f : ℕ → ℚ) (n : ℕ) : accum f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

abbrev normT := PhysicalSum.ChainRim.PackedRow.MenuDP.factor

def bound (c v n j f g : ℕ) :=
  if 1 < c+n then 0 else
  accum (fun s => accum (fun r => accum (fun p => accum (fun y =>
    let x := upperCell p y s r f g
    if x=0 then 0 else (x:ℚ) / (normT 3 0 * normT 3 s) *
      broadCost s (c-v) (3-j) j (3-(c+n)) p y)
      4) (3-(c+n)+1)) 4) (c-v+1)

theorem broadPos (s R u j N p y : ℕ) : 0 ≤ broadCost s R u j N p y := by
  unfold broadCost
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sleepingNN ..))

theorem roughBounded {c v n j : ℕ} {d : Fin 4} {m w : Mask}
    (hc : c+n ≤ 3) (hv : v ≤ c) (fm : Front d m)
    (gm : v+n ≤ 1 → Rear (lateClass w (v+n)) w) :
    rough sharedRaw.expand 3 d c v n j m w ≤ bound c v n j m.card w.card := by
  have eq : bound c v n j m.card w.card =
      ∑ s ∈ range (c-v+1), ∑ r ∈ range 4, ∑ p ∈ range (3-(c+n)+1), ∑ y ∈ range 4,
        (upperCell p y s r m.card w.card:ℚ) / (normT 3 0 * normT 3 s) *
        broadCost s (c-v) (3-j) j (3-(c+n)) p y := by
    simp only [bound,accumEq]
    split
    · symm
      iterate 4
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
      rename_i s hs r hr p hp
      simp [upperCell,show p < 2 by omega]
    iterate 4
      apply sum_congr rfl
      intro i hi
    split
    · rename_i e; rw [e]; simp
    rfl
  rw [eq]
  unfold rough
  simp only [if_pos (show v+n ≤ 5 by omega)]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · iterate 4
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
    rename_i s hs r hr p hp
    have h : p+s ≤ 3 := by omega
    rw [sharedCell,sparseEq h (by omega),show Region.short.high = false by simp [Region.high]]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (upperCellBound h (by omega) fm (fun hp => gm (by omega))))
      (mul_nonneg (factorOk ..).le (factorOk ..).le)) (broadPos ..)
  intro b _ hb
  simp only [smallCell sharedRaw (by decide : 3 ≤ 12) d c (v+n) m w b _ _ _ hb,abs_zero,zero_mul,sum_const_zero]

#print axioms roughBounded
theorem smoke : bound 1 1 0 1 1 1 ≤ 1 := by decide +kernel
