import Uniform2754OutsideTripleLoadBandLocal
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OutsideTripleLoadBandTable16
import Uniform2754OutsideTripleLoadBandTable18
import Uniform2754OutsideTripleLoadBandTable20
import Uniform2754OutsideTripleLoadBandTable22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Width bias, two release ages and arbitrary positive surcharges.
The sets count the still eligible labels in each group. -/
structure Ages (n : ℕ) where
  eligible : Finset (Fin n)
  wide : Finset (Fin n)
  narrow : Finset (Fin n)
  extra : Fin n → ℚ
  bias : ℚ
  nonnegative : ∀ i, 0 ≤ extra i
  pos : 0 ≤ bias

def Ages.units (a : Ages n) (i : Fin n) : ℚ :=
  (if i ∈ a.eligible then a.bias else 0) + (if i ∈ a.wide then 3 else 0) +
  (if i ∈ a.narrow then 1 else 0) + a.extra i

def Ages.price (a : Ages n) (i : Fin n) := a.units i * (2050/2048) / 2048

def Ages.surcharge (a : Ages n) : ℚ :=
  3 * a.wide.card + a.narrow.card + ∑ i,a.extra i

theorem Ages.sum (a : Ages n) : ∑ i,a.price i =
    (a.bias*a.eligible.card+a.surcharge)*(2050/2048)/2048 := by
  unfold price units surcharge
  rw [←sum_div,←sum_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  rw [←sum_filter,←sum_filter,←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

def Ages.fits (a : Ages n) (Q : ℕ) :=
  (a.bias*a.eligible.card + a.surcharge)*(2050/2048) ≤ Q

theorem Ages.affords {e : Token} {Q : ℕ} (a : Ages n) (cap : a.fits Q)
    (rate : ∀ i, Local k t r W i e (a.price i)) :
    affordableQ Q k t r W e := by
  refine ⟨a.price,?_,?_,rate⟩
  · intro i
    have hb := a.pos
    have h := a.nonnegative i
    unfold price units
    split_ifs <;> positivity
  rw [a.sum]
  exact div_le_div_of_nonneg_right cap (by norm_num)

theorem Ages.cap25 (a : Ages n) (low : a.eligible.card ≤ 19)
    (width : a.bias ≤ 16/15) (excess : a.surcharge ≤ 4) : a.fits 25 := by
  have b : (a.eligible.card:ℚ) ≤ 19 := by exact_mod_cast low
  unfold fits
  push_cast
  linarith only [mul_le_mul width b (Nat.cast_nonneg _) (by norm_num),excess]

theorem Ages.cap30 (a : Ages n) (low : a.eligible.card ≤ 27)
    (width : a.bias ≤ 16/15) (excess : a.surcharge ≤ 1) : a.fits 30 := by
  have b : (a.eligible.card:ℚ) ≤ 27 := by exact_mod_cast low
  unfold fits
  push_cast
  linarith only [mul_le_mul width b (Nat.cast_nonneg _) (by norm_num),excess]

/-- The paid alias cannot support a marker in the first half. -/
theorem paidNearZero {i : Fin n} {e : Token} {b : ℕ}
    (paid : ∀ a,W a ≠ 0 → ClassAt k t r true (a i))
    (u : e ∈ tokens) (low : b < 12) (hit : Hits b e) : Local k t r W i e 0 := by
  intro a
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i h
    have hx : W (Function.update a i x) = 0 := by
      by_contra nh
      have p := paid _ nh
      rw [Function.update_self] at p
      exact silent p u (Nat.zero_le b) low hit h
    rw [hx]
  exact le_rfl
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem Ages.pricePos (a : Ages n) (i : Fin n) : 0 ≤ a.price i := by
  have hb := a.pos
  have h := a.nonnegative i
  unfold price units
  split_ifs <;> positivity

theorem Ages.nearOffer (a : Ages n) {Q : ℕ} (cap : a.fits Q)
    {i : Fin n} (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    {e : Token} {b : ℕ} (u : e ∈ tokens) (low : b < 12) (hit : Hits b e)
    (rates : ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    affordableQ Q k t r W e := by
  apply a.affords cap
  intro j
  by_cases eq : j=i
  · subst j
    intro x
    exact (paidNearZero paid u low hit x).trans (mul_le_mul_of_nonneg_right (a.pricePos i)
      (sum_nonneg fun _ _ => nn _))
  exact rates j eq

theorem Ages.survive (a : Ages n) {i : Fin n} (hi : i ∉ a.eligible) :
    a.eligible.card + 1 ≤ n := by
  have x := card_le_univ (insert i a.eligible)
  rwa [card_insert_of_notMem hi,Fintype.card_fin] at x

/-- Each marker can have its own eligibility, release sets and extra prices.
No additional estimate is needed for the prescribed offer. -/
theorem pricedAges {i : Fin n} {Q : ℕ} {c : ℚ} (cost : NearCost Q c)
    (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    (ht : t < 44) (hn : n ≤ 28)
    (rate : ∀ e ∈ tokens, ∀ b, b < 12 → Hits b e →
      ∃ a : Ages n, a.fits Q ∧ ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    mass W (fun x => repair t k n x r) ≤ c * ∑ x,W x := by
  have pr : ∀ e ∈ tokens, ∀ b, 0 ≤ b → b < 12 → Hits b e → affordableQ Q k t r W e := by
    intro e u b _ low hit
    obtain ⟨a,fit,rates⟩ := rate e u b low hit
    exact a.nearOffer fit nn paid u low hit rates
  have x := loadNear cost nn (localHalfQ nn pr) ht hn
  change _ ≤ c * mass W (realizes k t r []) at x
  simpa [mass,realizes] using x

theorem narrowAges {i : Fin n}
    (nn : ∀ x,0 ≤ W x) (paid : ∀ x,W x ≠ 0 → ClassAt k t r true (x i))
    (ht : t < 44) (hn : n ≤ 20)
    (rate : ∀ e ∈ tokens, ∀ b, b < 12 → Hits b e →
      ∃ a : Ages n, i ∉ a.eligible ∧ a.bias ≤ 16/15 ∧ a.surcharge ≤ 4 ∧
      ∀ j, j ≠ i → Local k t r W j e (a.price j)) :
    mass W (fun x => repair t k n x r) ≤ 1/64 * ∑ x,W x := by
  apply pricedAges cost25 nn paid ht (by omega)
  intro e u b h g
  obtain ⟨a,l,w,d,s⟩ := rate e u b h g
  have := a.survive l
  exact ⟨a,a.cap25 (by omega) w d,s⟩
end
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
