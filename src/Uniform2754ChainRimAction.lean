import Uniform2754ChainRimGuard
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack









variable {I : Type}

theorem planOrder {s : Marked} {q : ℕ} {r : ℚ} (hr : 0 ≤ r) (hs : Sound s q)
    {f g : ℕ → ℕ → ℕ → ℚ}
    (h : ∀ n t c, Reach s q n t c → f n t c ≤ g n t c) :
    planned s (q-s.base.size) r f ≤ planned s (q-s.base.size) r g := by
  unfold planned dualScan scan
  repeat' (refine sum_le_sum fun i hi => ?_; apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity))
  apply h
  simp only [mem_range,Sound,Reach,Counts.size] at *
  omega

theorem planSum (s : Marked) (p : ℕ) (r : ℚ) (J : Finset I)
    (f : I → ℕ → ℕ → ℕ → ℚ) :
    (∑ i ∈ J, planned s p r (f i)) = planned s p r (fun n t c => ∑ i ∈ J,f i n t c) := by
  simp only [planned,dualScan,scan]
  iterate 5
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro a _
    rw [←mul_sum]
    all_goals congr 1

theorem planNonneg (s : Marked) (p : ℕ) (r : ℚ) (hr : 0 ≤ r)
    (f : ℕ → ℕ → ℕ → ℚ) (h : ∀ n t c,0 ≤ f n t c) :
    0 ≤ planned s p r f := by
  unfold planned
  refine dualNN fun _ _ => dualNN fun _ _ => scanNN (fun _ => by unfold Cohorts.unit; positivity)
    (fun _ => h ..)

def current (u : ℕ) (b : Fin 11) := max 1 (4096 * startRate u b.val)

theorem currentPos (u : ℕ) (b : Fin 11) : 0 ≤ current u b :=
  le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left _ _)

theorem pairPositive (u k q : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Trace) :
    0 ≤ taggedEstimate u k q b m s V := by
  refine planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t c
  unfold mixedPrice
  split
  · exact le_max_left ..
  exact le_rfl

theorem finishPositive (u k q : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : FinishTrace) :
    0 ≤ finishEstimate u k q b m s V := by
  refine planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t c
  unfold finishPrice
  split
  · exact le_max_left ..
  exact le_rfl

def pairedStep (s : Marked) (q k : ℕ) (r : ℚ)
    (A : ℕ → ℕ → ℕ → Bool → ℚ) (V : Trace) :=
  planned s (q-s.base.size) r fun n t c =>
    if n < k then
      ∑ j ∈ range (s.base.lit+n+1),
        (A n t j false * V j n t c 0 + A n t j true * V j n t c 1)
    else 0

def lastStep (s : Marked) (q k : ℕ) (r : ℚ)
    (A : ℕ → ℕ → ℕ → ℚ) (V : FinishTrace) :=
  planned s (q-s.base.size) r fun n t c =>
    if n < k then
      ∑ j ∈ range (s.base.lit+n+1),A n t j * V j n t c
    else 0

theorem Reach.fit {s : Marked} {q n t c : ℕ} (h : Reach s q n t c) :
    s.base.lit + (n-t) + t ≤ q ∧ s.base.lit+n ≤ q ∧ (n-t)+t=n := by
  unfold Reach at h
  omega

theorem lastMany {u k q : ℕ} {b : Fin 11} {m : Mask} {s : Marked}
    (J : Finset I) (Y : I → FinishTrace) (V : FinishTrace)
    (A : ℕ → ℕ → ℕ → ℚ) (hs : Sound s q)
    (bound : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n,
      max 0 (plain u b m s.base.lit (n-t) t j) ≤ A n t j)
    (safe : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n,
       (∀ i ∈ J, 0 ≤ Y i j n t c) ∧ (∑ i ∈ J,Y i j n t c) ≤ V j n t c) :
    (∑ i ∈ J,finishEstimate u k q b m s (Y i)) ≤ lastStep s q k (current u b) A V := by
  unfold finishEstimate lastStep
  rw [planSum]
  apply planOrder (currentPos ..) hs
  intro n t c hc
  by_cases hk : n<k
  case neg => simp [finishPrice,hk]
  simp only [finishPrice,if_pos hk]
  have l := hc.fit.2.2
  have e : s.base.lit + (n-t) + t = s.base.lit+n := by omega
  refine le_trans (b := ∑ i ∈ J,∑ j ∈ range (s.base.lit+n+1), A n t j * Y i j n t c) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have x := unpack u b m 1 s.base.lit (n-t) t (fun j => Y i j n t c)
    rw [l,e] at x
    rw [x]
    exact roll _ _ _ _ (fun j hj => bound n t c hc hk j hj)
      (fun j hj => ⟨(safe n t c hc hk j hj).1 i hi, le_rfl⟩)
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum]
  have z := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (safe n t c hc hk j z).2
    ((le_max_left ..).trans (bound n t c hc hk j z))
theorem pairMany {u k q : ℕ} {b : Fin 11} {m : Mask} {s : Marked}
    (J : Finset I) (Y : I → Trace) (V : Trace)
    (A : ℕ → ℕ → ℕ → Bool → ℚ) (hs : Sound s q)
    (bound : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n, ∀ z,
      max 0 (splitTag u b m s.base.lit (n-t) t j z) ≤ A n t j z)
    (gate : ∀ n t, A n t (s.base.lit+n) true = 0)
    (safe : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n, ∀ z ≤ 1,
       (∀ i ∈ J, 0 ≤ Y i j n t c z) ∧
       ((j=s.base.lit+n → z=0) → (∑ i ∈ J,Y i j n t c z) ≤ V j n t c z)) :
    (∑ i ∈ J,taggedEstimate u k q b m s (Y i)) ≤ pairedStep s q k (current u b) A V := by
  unfold taggedEstimate pairedStep
  rw [planSum]
  apply planOrder (currentPos ..) hs
  intro n t c hc
  by_cases hk : n<k
  case neg => simp [mixedPrice,hk]
  simp only [mixedPrice,if_pos hk]
  have l := hc.fit.2.2
  have e : s.base.lit + (n-t) + t = s.base.lit+n := by omega
  refine le_trans (b := ∑ i ∈ J,∑ j ∈ range (s.base.lit+n+1),
    (A n t j false * Y i j n t c 0 + A n t j true * Y i j n t c 1)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have x := pairedRoll (u:=u) (b:=b) (m:=m) (k:=s.base.lit) (l:=n-t) (t:=t)
      (A n t) (fun j z => Y i j n t c z) (fun j z => Y i j n t c z)
      (fun z j hj => bound n t c hc hk j (by omega) z)
      (fun j hj z hz => ⟨(safe n t c hc hk j (by omega) z hz).1 i hi,le_rfl⟩)
    rw [l,e] at x
    exact x
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have a := Nat.lt_succ_iff.mp (mem_range.mp hj)
  refine add_le_add (mul_le_mul_of_nonneg_left ((safe n t c hc hk j a 0 (by decide)).2
    (fun _ => rfl)) ((le_max_left ..).trans (bound n t c hc hk j a false))) ?_
  by_cases h : j=s.base.lit+n
  · simp [h,gate]
  exact mul_le_mul_of_nonneg_left ((safe n t c hc hk j a 1 le_rfl).2 (fun x => (h x).elim))
    ((le_max_left ..).trans (bound n t c hc hk j a true))
abbrev PairCharges := (Fin 11) → Mask → ℕ → ℕ → ℕ → ℕ → Bool → ℚ
abbrev EndCharges := Mask → ℕ → ℕ → ℕ → ℕ → ℚ

structure Accounts (u q : ℕ) (A : PairCharges) (D : EndCharges) : Prop where
  safe : ∀ b : Fin 11, b.val<8 → ∀ m k n t, t ≤ n → k+n ≤ q → ∀ j ≤ k+n, ∀ z,
    max 0 (splitTag u b m k (n-t) t j z) ≤ A b m k n t j z
  stop : ∀ b m k n t, A b m k n t (k+n) true = 0
  last : ∀ m k n t, t ≤ n → k+n ≤ q → ∀ j ≤ k+n,
    max 0 (plain u 8 m k (n-t) t j) ≤ D m k n t j

variable {u q k : ℕ} {A : PairCharges} {D : EndCharges}

def close (u k q : ℕ) (D : EndCharges) (s : Marked) (T : EndPrices) :=
  ∑ m : Mask, lastStep s q k (current u 8) (D m s.base.lit)
    (fun j n t c => max 0 (T m j n t c))

theorem closeBound (h : Accounts u q A D) {s : Marked} (hs : Sound s q)
    (J : Finset Band) (a : ℕ) (T : EndPrices) :
    (∑ i ∈ J, max 0 (finalPrice u k q s (light i a T))) ≤ close u k q D s T := by
  have hp (i : Band) : 0 ≤ finalPrice u k q s (light i a T) :=
    sum_nonneg fun _ _ => finishPositive ..
  simp only [max_eq_right (hp _)]
  unfold finalPrice close
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  refine lastMany J (fun i => light i a T m) _ _ hs ?_ ?_
  · exact fun n t c r _ j hj => h.last m _ _ _ r.1 r.fit.2.1 j hj
  intro n t c _ _ j _
  constructor
  · intro i _
    unfold light
    split
    · exact le_max_left ..
    exact le_rfl
  simp only [light,sum_ite_eq]
  split
  · exact le_rfl
  exact le_max_left ..

def pooled (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (Y : WordPrice) :=
  ∑ m ∈ first d, pairedStep s q k (current u 7) (A 7 m s.base.lit)
    (fun j n t c z => close u k q D (s.step j n t c z) (Y s m j n t c z))

theorem pooledBound (h : Accounts u q A D) {s : Marked} (hs : Sound s q)
    (J : Finset Band) (a : ℕ) (d : Fin 4) (Y : WordPrice) :
    (∑ i ∈ J, max 0 (matrixEnd u k q i d Y a s)) ≤ pooled u k q d A D s Y := by
  have hp (i : Band) : 0 ≤ ∑ m ∈ first d,taggedEstimate u k q 7 m s
      (nextPrice u k q i s m a Y) := sum_nonneg fun _ _ => pairPositive ..
  simp only [matrixEnd,max_eq_right (hp _),pooled]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  refine pairMany J (fun i => nextPrice u k q i s m a Y) _ _ hs ?_ (h.stop _ _ _) ?_
  · exact fun n t c r _ j hj z => h.safe 7 (by decide) m _ _ _ r.1 r.fit.2.1 j hj z
  intro n t c r _ j hj z hz
  exact ⟨fun _ _ => le_max_left ..,fun e => closeBound h (hs.advance r hj hz e)
    J (max a n) (Y s m j n t c z)⟩

def sweep (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (Y : WordPrice) : ℕ → Marked → ℚ
  | 0, s => pooled u k q d A D s Y
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    pairedStep s q k (current u b) (A b ∅ s.base.lit)
      fun j n t c z => sweep u k q d A D Y p (s.step j n t c z)

theorem sweepBound (h : Accounts u q A D) (J : Finset Band) (d : Fin 4) (Y : WordPrice)
    (p a : ℕ) {s : Marked} (hs : Sound s q) :
    (∑ i ∈ J, markedTotal u k q (matrixEnd u k q i d Y) p a s) ≤ sweep u k q d A D Y p s := by
  induction p generalizing s a with
  | zero => exact pooledBound h hs J a d Y
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    let F : Band → Trace := fun i j n t c z => markedTotal u k q (matrixEnd u k q i d Y)
        p (max a n) (s.step j n t c z)
    have hp (i : Band) := pairPositive u k q b ∅ s (F i)
    change (∑ i ∈ J, max 0 (taggedEstimate u k q b ∅ s (F i))) ≤ _
    simp only [max_eq_right (hp _)]
    rw [sweep]
    refine pairMany J F _ _ hs ?_ (h.stop _ _ _) ?_
    · exact fun n t c r _ j hj z => h.safe b (by unfold b; simp; omega) ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    refine ⟨?_,fun e => ih (max a n) (hs.advance r hj hz e)⟩
    intro i _
    unfold F
    cases p <;> rw [markedTotal] <;> exact le_max_left ..

def entry (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (Y : WordPrice)
    (i : ℕ) := if i=0 then 0 else sweep u k q d A D Y 7 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem entryBound (h : Accounts u q A D) (J : Finset Band) (d : Fin 4) (Y : WordPrice)
    {i : ℕ} (hi : i ≤ q) :
    (∑ j ∈ J,markedInitial u k q (matrixEnd u k q j d Y) i) ≤ entry u k q d A D Y i := by
  by_cases z : i=0
  · simp [markedInitial,entry,z]
  simp only [markedInitial,entry,if_neg z]
  exact sweepBound h J d Y 7 0 (by simp [Sound,Counts.size,hi])
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
def accountRate (A : ℕ → PairCharges) (D : EndCharges) (Y : Tables) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1)
      (entry (Event.width k) 26 (i.val+1) d (A (Event.width k)) D (Y k (i.val+1) d))

theorem rootMany (J : Finset Band) (u q : ℕ) (F : Band → ℕ → ℚ) (V : ℕ → ℚ)
    (h : ∀ i ≤ q,(∑ j ∈ J,F j i) ≤ V i) :
    (∑ j ∈ J,rootMix u q (F j)) ≤ rootMix u q V := by
  unfold rootMix
  rw [←sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  rw [←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i (by simpa using hi))
    (by positivity)) (by positivity)

theorem accountBound (A : ℕ → PairCharges) (D : EndCharges)
    (h : ∀ u q, q ≤ 28 → Accounts u q (A u) D) (J : Finset Band) (Y : Tables) :
    (∑ j ∈ J,tableCost (directEstimate j Y)) ≤ tableCost (accountRate A D Y) := by
  have e : (∑ j ∈ J,tableCost (directEstimate j Y)) =
      tableCost (fun k i => ∑ j ∈ J,directEstimate j Y k i) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro k i
  unfold accountRate directEstimate taggedRate
  by_cases low : i.val+1 ≤ 2
  · simp [low]
  simp only [if_neg low]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact rootMany J _ _ (fun j => markedInitial _ _ _ (matrixEnd _ _ _ j d _)) _
    (fun _ hi => entryBound (h _ _ (by omega)) J d (Y k (i.val+1) d) hi)

def maskSlot (m : Mask) := xSlot (fun x => decide (x ∈ m))

theorem maskSlot_ok (m : Mask) : masked (maskSlot m) = m := by
  have a : xCode (maskSlot m) = (fun x => decide (x ∈ m)) := maskFlags.apply_symm_apply _
  ext x
  simp [masked,←show xCode (maskSlot m) x = (maskSlot m).val.testBit x.val by rfl,a]

abbrev Shelf := ℕ → Fin 11 → ℕ → Catalogue

def lanes (P : Shelf) (unit u : ℕ) : PairCharges := fun b m k n t j z =>
  if z ∧ j=k+n then 0 else
    splitPrice (P u b 0) (P u b 2) (decide (t=0)) b.val unit (k+n) (n-t) t j (maskSlot m) z /
      (unit:ℚ)

def finalLane (E : Catalogue) (unit : ℕ) : EndCharges := fun m k n t j =>
  finalCost E 8 unit (k+n) (n-t) t j (maskSlot m) / (unit:ℚ)

theorem ledger {P : Shelf} {E : Catalogue}
    (listed : ∀ u (b : Fin 11), b.val < 8 → ∀ n, n=0 ∨ n=2 → Listed (P u b n) u b n)
    (last : Listed E 16 8 1) {unit : ℕ} (hu : 0 < unit) (u q : ℕ) (hq : q ≤ 28) :
    Accounts u q (lanes P unit u) (finalLane E unit) := by
  constructor
  · intro b hb m k n t ht a j hj z
    have e : k+(n-t)+t=k+n := by omega
    unfold lanes
    split
    · rename_i h
      rw [h.1,h.2,←e,noTag]
      simp
    have r := splitPrice_ok (listed u b hb 0 (Or.inl rfl)) (listed u b hb 2 (Or.inr rfl))
      hb (k:=k) (l:=n-t) (t:=t) (j:=j) hu (by omega) (by omega)
      (decide (t=0)) (by simp) (maskSlot m) z
    rw [maskSlot_ok,e] at r
    exact r
  · intros
    simp [lanes]
  intro m k n t ht a j hj
  have e : k+(n-t)+t=k+n := by omega
  have r := finalCost_ok (endListed (u:=u) last) (k:=k) (l:=n-t) (t:=t) (j:=j)
    hu (by omega) (by omega) (maskSlot m)
  rw [maskSlot_ok,e] at r
  exact r

