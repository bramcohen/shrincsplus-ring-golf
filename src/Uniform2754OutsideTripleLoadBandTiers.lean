import Uniform2754OutsideTripleLoadBandTable16
import Uniform2754OutsideTripleLoadBandTable18
import Uniform2754OutsideTripleLoadBandTable20
import Uniform2754OutsideTripleLoadBandTable22
import Uniform2754OutsideTripleLoadBandPhysical

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000


def dyadic16 : NearCost 16 (2373008756136/2^48) where
  fee := load16Fee
  finish := load16Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load16Step b s h
  price := by decide +kernel

def dyadic18 : NearCost 18 (2720955434210/2^48) where
  fee := load18Fee
  finish := load18Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load18Step b s h
  price := by decide +kernel

def dyadic20 : NearCost 20 (3101042577565/2^48) where
  fee := load20Fee
  finish := load20Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load20Step b s h
  price := by decide +kernel

def dyadic22 : NearCost 22 (3532468397304/2^48) where
  fee := load22Fee
  finish := load22Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load22Step b s h
  price := by decide +kernel

def dyadic25 : NearCost 25 (4352022792723/2^48) where
  fee := load25Fee
  finish := load25Done
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using load25Step b s h
  price := by decide +kernel

def dyadic30 : NearCost 30 (6832514161736/2^48) where
  fee := halfFee
  finish := halfDone
  step := by
    intro b s h
    simpa only [Nat.cast_ofNat] using halfStep b s h
  price := by decide +kernel

def tier (n : ℕ) : ℕ :=
  if n ≤ 12 then 16 else
  if n ≤ 14 then 18 else
  if n ≤ 15 then 20 else
  if n ≤ 17 then 22 else
  if n ≤ 20 then 25 else
  30

def tierPrice (n : ℕ) : ℚ :=
  if n ≤ 12 then 2373008756136/2^48 else
  if n ≤ 14 then 2720955434210/2^48 else
  if n ≤ 15 then 3101042577565/2^48 else
  if n ≤ 17 then 3532468397304/2^48 else
  if n ≤ 20 then 4352022792723/2^48 else
  6832514161736/2^48

def tierCost (n : ℕ) : NearCost (tier n) (tierPrice n) := by
  unfold tier tierPrice
  split_ifs
  · exact dyadic16
  · exact dyadic18
  · exact dyadic20
  · exact dyadic22
  · exact dyadic25
  · exact dyadic30

def allowance (n : ℕ) : ℚ := if n ≤ 20 then 4 else 1

theorem tierCap : ∀ n : Fin 29,
    ((16:ℚ)/15*(↑(n.val-1):ℚ)+allowance n.val)*(2050/2048) ≤
      (tier n.val:ℚ) := by decide +kernel

theorem tierFits {n : ℕ} (a : Ages n) {i : Fin n} (hi : i ∉ a.eligible)
    (hn : n ≤ 28) (width : a.bias ≤ 16/15) (excess : a.surcharge ≤ allowance n) :
    a.fits (tier n) := by
  have := a.survive hi
  have le : (a.eligible.card:ℚ) ≤ (↑(n-1):ℚ) := by exact_mod_cast (by omega : a.eligible.card ≤ n-1)
  refine le_trans ?_ (tierCap ⟨n,by omega⟩)
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul width le (Nat.cast_nonneg _) (by norm_num)) excess) (by norm_num)

theorem tierAges {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}
    (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    (ht : t < 44) (hn : n ≤ 28)
    (rate : ∀ e ∈ tokens, ∀ b, b < 12 → Hits b e →
      ∃ a : Ages n, i ∉ a.eligible ∧ a.bias ≤ 16/15 ∧ a.surcharge ≤ allowance n ∧
      ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    mass W (fun x => repair t k n x r) ≤ tierPrice n * ∑ x,W x := by
  apply pricedAges (tierCost n) nn paid ht hn
  intro e u b h g
  obtain ⟨a,l,w,d,s⟩ := rate e u b h g
  exact ⟨a,tierFits a l hn w d,s⟩

#print axioms tierAges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
