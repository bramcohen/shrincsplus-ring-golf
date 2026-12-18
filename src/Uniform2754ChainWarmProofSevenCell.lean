import Uniform2754ChainWarmProofSevenMenus
import Uniform2754ChainWarmProofRows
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

namespace SevenPool
def upperCell (p y s r f g : ℕ) :=
  if p < 2 then 0 else
  loop (fun a => loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket 7 a (upF f a h) * h.choose r) *
      (raiseTicket 7 e (upG g s e j) * (e-s).descFactorial r)
    else 0) (a+1)) 8

theorem upperCellBound {p y s r count lim : ℕ} {d : Fin 4} {m w : Mask}
    (budget : p+s ≤ 7) (hc : count+p ≤ 7) (fm : Front d m) (gm : 2 ≤ p → Rear (lateClass w lim) w) :
    sparseCell 7 p y s r .short (frontRow 7 d count m false)
      (backRow 7 (lateClass w lim) w false s) ≤ upperCell p y s r m.card w.card := by
  have front : ∀ a ≤ p, ∀ h ≤ a,
      frontRow 7 d count m false a h ≤ upF m.card a h :=
    fun a ha h hh => fm ⟨count,by omega⟩ ⟨a,by omega⟩ ⟨h,by omega⟩ hh (by dsimp; omega)
  have early : ∀ a < 2, a ≤ p → ∀ h ≤ a, frontRow 7 d count m false a h = 0 := by
    intro a ha hap h hh
    have u := front a (by omega) h hh
    have z : upF m.card a h = 0 := by
      have hm : m.card ≤ 4 := by simpa using card_le_univ m
      generalize m.card = k at hm ⊢
      interval_cases k <;> interval_cases a <;> interval_cases h <;> decide +kernel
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
    · rw [early a (by omega) (by omega) t (by omega)]
      simp [raiseTicket]
    rfl
  iterate 2
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
  rename_i a ha
  split
  · have late : ∀ e ≤ 7, ∀ j ≤ e, s ≤ e →
        backRow 7 (lateClass w lim) w false s e j ≤ upG w.card s e j :=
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
  if 5 < c+n then 0 else
  accum (fun s => accum (fun r => accum (fun p => accum (fun y =>
    let x := upperCell p y s r f g
    if x=0 then 0 else (x:ℚ) / (normT 7 0 * normT 7 s) *
      broadCost s (c-v) (7-j) j (7-(c+n)) p y)
      8) (7-(c+n)+1)) 8) (c-v+1)

theorem broadPos (s R u j N p y : ℕ) : 0 ≤ broadCost s R u j N p y := by
  unfold broadCost
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sleepingNN ..))

theorem roughBounded {c v n j : ℕ} {d : Fin 4} {m w : Mask}
    (hc : c+n ≤ 7) (hv : v ≤ c) (fm : Front d m)
    (gm : v+n ≤ 5 → Rear (lateClass w (v+n)) w) :
    rough sharedRaw.expand 7 d c v n j m w ≤ bound c v n j m.card w.card := by
  have eq : bound c v n j m.card w.card =
      ∑ s ∈ range (c-v+1), ∑ r ∈ range 8, ∑ p ∈ range (7-(c+n)+1), ∑ y ∈ range 8,
        (upperCell p y s r m.card w.card:ℚ) / (normT 7 0 * normT 7 s) *
        broadCost s (c-v) (7-j) j (7-(c+n)) p y := by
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
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · iterate 4
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
    rename_i s hs r hr p hp
    have h : p+s ≤ 7 := by omega
    rw [sharedCell,sparseEq h (by omega),show Region.short.high = false by simp [Region.high]]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (upperCellBound h (by omega) fm (fun hp => by rw [if_pos (show v+n ≤ 5 by omega)]; exact gm (by omega))))
      (mul_nonneg (factorOk ..).le (factorOk ..).le)) (broadPos ..)
  intro b _ hb
  simp only [smallCell sharedRaw (by decide : 7 ≤ 12) d c (if v+n ≤ 5 then v+n else min 7 (blockLimit (v+n))) m w b _ _ _ hb,abs_zero,zero_mul,sum_const_zero]

#print axioms roughBounded
abbrev D3 := finalLane HistU16B8N1.catalogue (2^500)
abbrev A3 (u : ℕ) := lanes shelf (2^500) u

def tail (c v f : ℕ) :=
  ∑ w : Mask, banded (7-c) (min (7-c) 2) fun n =>
    if 5 < c+n then 0 else ∑ j ∈ range (v+n+1),peak n (fun t => D3 w v n t j) *
      max 0 (bound c v n j f w.card)

theorem bandMono {n t : ℕ} (ht : t ≤ n) (F G : ℕ → ℚ)
    (h : ∀ i ≤ n,F i ≤ G i) : banded n t F ≤ banded n t G := by
  unfold banded lift scan
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply sum_le_sum
  intro b hb
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply h
  rw [mem_range] at ha hb
  omega

def MenuChecks : Prop :=
  (∀ d, ∀ m ∈ Bands.first d, Front d m) ∧ (∀ w,∀ i ≤ 5,Rear (lateClass w i) w)

theorem tailBound (ck : MenuChecks) {c v : ℕ} (hc : c ≤ 7) (hv : v ≤ c)
    (d : Fin 4) (m : Mask) (hm : m ∈ Bands.first d) :
    Tight.tailCost sharedRaw.expand 7 26 d D3 c v m ≤ tail c v m.card := by
  apply sum_le_sum
  intro w _
  apply bandMono (min_le_left ..)
  intro n hn
  have e (j) := roughBounded (j:=j) (show c+n ≤ 7 by omega) hv (ck.1 d m hm) (fun h => ck.2 w _ h)
  rw [if_pos (show n < 26 by omega)]
  split
  · rename_i t
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    have z := e j
    rw [bound,if_pos t] at z
    rw [max_eq_left z,mul_zero]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (e j)) (peakNN ..)

#print axioms tailBound


