import Uniform2754ChainWarmProofTraceLagHornerLoopPay
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Price
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Quote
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


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000
open Forward.RoundedRates
open Forward.RoundedRates.Direct.Inverse
open Forward.RoundedRates.Direct.Inverse.Frames
open WarmCore.Intake.Light

def firstSize (m : ℕ) :=
  (m%2) + ((m>>>1)%2) + ((m>>>2)%2) + ((m>>>3)%2)

def lastSize (v : ℕ) :=
  if v = 4 ∨ v = 8 then 5 else firstSize v

theorem getSize (m : Mask) : firstSize (maskSlot m).val = m.card := by
  have e : ∀ x : Fin 16, firstSize (maskSlot (masked x)).val = (masked x).card := by
    decide +kernel
  simpa only [maskSlot_ok] using e (maskSlot m)

theorem getLastSize (v : Mask) : lastSize (maskSlot v).val = key v := by
  have e : ∀ x : Fin 16, (maskSlot (masked x)).val = x.val := by decide +kernel
  have eq : PhysicalSum.ChainRim.PackedRow.isolated v ↔
      (maskSlot v).val = 4 ∨ (maskSlot v).val = 8 := by
    constructor
    · rintro ⟨i,h,rfl⟩
      have : i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl <;> decide +kernel
    intro h
    have k : maskSlot v = 4 ∨ maskSlot v = 8 := by omega
    rw [←maskSlot_ok v]
    rcases k with h|h <;> rw [h] <;> unfold PhysicalSum.ChainRim.PackedRow.isolated <;> decide +kernel
  simp only [lastSize,key,eq,getSize]

def fee8 (m v s p y : ℕ) :=
  chargeGroup (firstSize m) (lastSize v) s p y * p.factorial * 2048^(8-(s+p))

def charged8 (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k s p y : ℕ) :=
  let fee := fee8 m v s p y
  if fee = 0 then 0 else
    fee * Tight.loop (fun j => Tight.loop (fun b =>
      entireRead 8 5 W D Z₁ Z₂ m v k j b s p y) (9-k)) (k-s+1)

def row8 (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k : ℕ) :=
  Tight.loop (fun s => Tight.loop (fun p => Tight.loop
    (fun y => charged8 W D Z₁ Z₂ m v k s p y) (s+p+1)) (9-k)) (k+1)

def checkedGroups := ∀ f, 1 ≤ f → f ≤ 4 → ∀ g ≤ 5,safeGroup f g = true

def checkedBills (d : Fin 4) (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∀ m ∈ Bands.first d,∀ k ≤ 5, ∀ j ≤ k,∀ b, k+b ≤ 5 → ∀ p,k+b+p ≤ 8 →
    Lag.Horner.Panel.totalBand 8 5 k j b p (maskSlot m).val WarmCore.Cube16B7.data
      WarmCore.Cube16B8.data Z₁ Z₂ < 2^1472

def weight (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) := fun l => Forward.RoundedRates.Send.Sleep.held 8 l (Forward.RoundedRates.Direct.Inverse.Frames.unified T B)

theorem upperFee {d : Fin 4} {m v : Mask} {k s p y : ℕ} (g : checkedGroups)
    (hm : m ∈ Bands.first d) (hk : k ≤ 8) (hx : (s,p,y) ∈ Forward.RoundedRates.Direct.Inverse.Frames.compactList 8 k) :
    amount m v (s,p,y) ≤ fee8 (maskSlot m).val (maskSlot v).val s p y := by
  simp only [Forward.RoundedRates.Direct.Inverse.Frames.compactList,mem_filter,mem_product,mem_range] at hx
  have hn : m.card ≠ 0 := by
    intro hz
    have h : m = ∅ := card_eq_zero.mp hz
    subst m
    fin_cases d <;> revert hm <;> decide +kernel
  have hf : m.card ≤ 4 := by simpa using card_le_univ m
  have hv : v.card ≤ 4 := by simpa using card_le_univ v
  have hg : key v ≤ 5 := by unfold key; split <;> omega
  simp only [amount,fee8,getSize,getLastSize]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (quoteBound (by omega) (by omega) (g _ (by omega) hf _ hg)))

theorem upperItem (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) {d : Fin 4}
    {Z₁ Z₂ : Lag.Horner.Schedule} (g : checkedGroups) (h : checkedBills d Z₁ Z₂)
    {m v : Mask} {k s p y : ℕ} (hm : m ∈ Bands.first d) (hk : k ≤ 8)
    (hx : (s,p,y) ∈ Forward.RoundedRates.Direct.Inverse.Frames.compactList 8 k) :
    amount m v (s,p,y) * (∑ j ∈ range (k-s+1), ∑ b ∈ range (8-k+1),
      bill T B 5 Z₁ Z₂ k m v (s,p,y) j b) ≤
    charged8 (weight T B) (Forward.RoundedRates.Direct.Inverse.Frames.discarded T B) Z₁ Z₂ (maskSlot m).val (maskSlot v).val k s p y := by
  apply le_trans (Nat.mul_le_mul_right _ (upperFee g hm hk hx))
  simp only [Forward.RoundedRates.Direct.Inverse.Frames.compactList,mem_filter,mem_product,mem_range] at hx
  simp only [charged8,Tight.loopEq]
  split
  · rename_i he
    rw [he,zero_mul]
  rw [show 9-k = 8-k+1 by omega]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  apply sum_le_sum
  intro b _
  have ok : k+b ≤ 5 → k+b+p ≤ 8 → Forward.RoundedRates.Direct.Inverse.Frames.packedSafe 8 5 Z₁ Z₂ (panelMask 8 m v k j b (s,p,y)) j b :=
    fun hb hp => h m hm k (by omega) j (by omega) b hb p hp
  unfold bill entireRead weight
  have e := loadedReadEq T B 5 Z₁ Z₂ m v k j b s p y (by omega) (by omega)
      (show s+p ≤ 8 by omega) ok
  rw [show Q8.val+1 = 8 by rfl] at e
  rw [e,leftDebt,debtReadEq (show 8 ≤ 28 by decide) (show s+p ≤ 8 by omega)
    (show y ≤ s+p by omega)] <;> exact le_rfl

#print axioms upperItem

theorem rowLe (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) {d : Fin 4}
    {Z₁ Z₂ : Lag.Horner.Schedule} (g : checkedGroups) (h : checkedBills d Z₁ Z₂)
    {m v : Mask} {k : ℕ} (hm : m ∈ Bands.first d) (hk : k ≤ 8) :
    (∑ x ∈ Forward.RoundedRates.Direct.Inverse.Frames.compactList 8 k,amount m v x * ∑ j ∈ range (k-x.1+1),∑ b ∈ range (8-k+1),
      bill T B 5 Z₁ Z₂ k m v x j b) ≤
    row8 (weight T B) (Forward.RoundedRates.Direct.Inverse.Frames.discarded T B) Z₁ Z₂ (maskSlot m).val (maskSlot v).val k := by
  apply le_trans (sum_le_sum (g:=fun x : Send.Shared.Index =>
    charged8 (weight T B) (Forward.RoundedRates.Direct.Inverse.Frames.discarded T B) Z₁ Z₂ (maskSlot m).val (maskSlot v).val k x.1 x.2.1 x.2.2)
    (fun x hx => upperItem T B g h hm hk hx))
  rw [Forward.RoundedRates.Direct.Inverse.Frames.compactList,sum_filter,sum_product]
  simp only [row8,Tight.loopEq,show 9-k=8-k+1 by omega]
  apply sum_le_sum
  intro s _
  rw [sum_product]
  apply sum_le_sum
  intro p _
  rw [←sum_filter]
  apply sum_le_sum_of_subset
  intro y hy
  have h : y ≤ p+s := (mem_filter.mp hy).2
  exact mem_range.mpr (by omega)

def owned (d m : ℕ) :=
  0 < m ∧ (if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3) = d

instance (d m : ℕ) : Decidable (owned d m) := by unfold owned; infer_instance

def subtotal (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (k m : ℕ) :=
  Tight.loop (fun v => row8 W D Z₁ Z₂ m v k) 16

def total (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (d : Fin 4) :=
  ∑ k ∈ range 9,∑ m ∈ (range 16).filter (owned d.val),subtotal W D Z₁ Z₂ k m

theorem putSlots (A : Finset Mask) (R : Finset ℕ) (h : ∀ m ∈ A,(maskSlot m).val ∈ R)
    (f : ℕ → ℕ) :
    ∑ m ∈ A,f (maskSlot m).val ≤ ∑ i ∈ R,f i := by
  rw [←sum_image]
  · apply sum_le_sum_of_subset
    rintro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact h m hm
  intro m _ v _ he
  have e := congrArg masked (Fin.ext he : maskSlot m = maskSlot v)
  simpa only [maskSlot_ok] using e

theorem ownedSlot (d : Fin 4) (m : Mask) (hm : m ∈ Bands.first d) :
    (maskSlot m).val ∈ (range 16).filter (owned d.val) := by
  have h : ∀ (z : Fin 16) (d : Fin 4),masked z ∈ Bands.first d → owned d.val z.val := by
    decide +kernel
  exact mem_filter.mpr ⟨mem_range.mpr (maskSlot m).isLt,h _ _ (by rwa [maskSlot_ok])⟩

theorem totalBound (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) {d : Fin 4}
    {Z₁ Z₂ : Lag.Horner.Schedule} (g : checkedGroups) (h : checkedBills d Z₁ Z₂)
    (r : Good) :
    Forward.RoundedRates.Direct.Inverse.Frames.complete T B d 5 Z₁ Z₂ ≤ total (weight T B) (Forward.RoundedRates.Direct.Inverse.Frames.discarded T B) Z₁ Z₂ d := by
  apply (capBound r T B d 5 Z₁ Z₂).trans
  unfold invoice total
  apply sum_le_sum
  intro k hk
  rw [mem_range] at hk
  rw [Forward.RoundedRates.Direct.Inverse.Frames.choices,sum_product]
  apply le_trans _ (putSlots _ _ (ownedSlot d) _)
  apply sum_le_sum
  intro m hm
  rw [sum_product,subtotal,Tight.loopEq]
  apply le_trans _ (putSlots univ _ (fun v _ => mem_range.mpr (maskSlot v).isLt) _)
  apply sum_le_sum
  intro v _
  exact rowLe T B g h hm (by omega)

#print axioms totalBound
