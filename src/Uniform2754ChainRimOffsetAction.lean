import Uniform2754ChainRimOffsetMatrix
import Uniform2754ChainRimAction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted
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
    {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (h : ∀ n t c y x, Reach s q n t c → f n t c y x ≤ g n t c y x) :
    Offset.planned s (q-s.base.size) r f ≤ Offset.planned s (q-s.base.size) r g := by
  unfold Offset.planned dualScan scan
  repeat' (refine sum_le_sum fun i hi => ?_; apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity))
  apply h
  simp only [mem_range,Sound,Reach,Counts.size] at *
  omega

theorem planSum (s : Marked) (p : ℕ) (r : ℚ) (J : Finset I)
    (f : I → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ i ∈ J, Offset.planned s p r (f i)) = Offset.planned s p r (fun n t c y x => ∑ i ∈ J,f i n t c y x) := by
  simp only [Offset.planned,dualScan,scan]
  iterate 5
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro a _
    rw [←mul_sum]
    all_goals congr 1

theorem planNonneg (s : Marked) (p : ℕ) (r : ℚ) (hr : 0 ≤ r)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (h : ∀ n t c y x,0 ≤ f n t c y x) :
    0 ≤ Offset.planned s p r f := by
  unfold Offset.planned
  refine dualNN fun _ _ => dualNN fun _ _ => scanNN (fun _ => by unfold Cohorts.unit; positivity)
    (fun _ => h ..)

theorem pairPositive (u k q : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Offset.Trace) :
    0 ≤ Offset.taggedEstimate u k q b m s V := by
  refine planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t c y x
  unfold Offset.mixedPrice
  split
  · exact le_max_left ..
  exact le_rfl

theorem finishPositive (u k q : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Offset.FinishTrace) :
    0 ≤ Offset.finishEstimate u k q b m s V := by
  refine planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t c y x
  unfold Offset.finishPrice
  split
  · exact le_max_left ..
  exact le_rfl

def pairedStep (s : Marked) (q k : ℕ) (r : ℚ)
    (A : ℕ → ℕ → ℕ → Bool → ℚ) (V : Offset.Trace) :=
  Offset.planned s (q-s.base.size) r fun n t c y x =>
    if n < k then
      ∑ j ∈ range (s.base.lit+n+1),
        (A n t j false * V j n t c y x 0 + A n t j true * V j n t c y x 1)
    else 0

def lastStep (s : Marked) (q k : ℕ) (r : ℚ)
    (A : ℕ → ℕ → ℕ → ℚ) (V : Offset.FinishTrace) :=
  Offset.planned s (q-s.base.size) r fun n t c y x =>
    if n < k then
      ∑ j ∈ range (s.base.lit+n+1),A n t j * V j n t c y x
    else 0

theorem lastMany {u k q : ℕ} {b : Fin 11} {m : Mask} {s : Marked}
    (J : Finset I) (Y : I → Offset.FinishTrace) (V : Offset.FinishTrace)
    (A : ℕ → ℕ → ℕ → ℚ) (hs : Sound s q)
    (bound : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n,
      max 0 (plain u b m s.base.lit (n-t) t j) ≤ A n t j)
    (safe : ∀ n t c y x, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n,
       (∀ i ∈ J, 0 ≤ Y i j n t c y x) ∧ (∑ i ∈ J,Y i j n t c y x) ≤ V j n t c y x) :
    (∑ i ∈ J,Offset.finishEstimate u k q b m s (Y i)) ≤ lastStep s q k (current u b) A V := by
  unfold Offset.finishEstimate lastStep
  rw [planSum]
  apply planOrder (currentPos ..) hs
  intro n t c y x hc
  by_cases hk : n<k
  case neg => simp [Offset.finishPrice,hk]
  simp only [Offset.finishPrice,if_pos hk]
  have l := hc.fit.2.2
  have e : s.base.lit + (n-t) + t = s.base.lit+n := by omega
  refine le_trans (b := ∑ i ∈ J,∑ j ∈ range (s.base.lit+n+1), A n t j * Y i j n t c y x) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have xu := unpack u b m 1 s.base.lit (n-t) t (fun j => Y i j n t c y x)
    rw [l,e] at xu
    rw [xu]
    exact roll _ _ _ _ (fun j hj => bound n t c hc hk j hj)
      (fun j hj => ⟨(safe n t c y x hc hk j hj).1 i hi, le_rfl⟩)
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum]
  have z := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (safe n t c y x hc hk j z).2
    ((le_max_left ..).trans (bound n t c hc hk j z))
theorem pairMany {u k q : ℕ} {b : Fin 11} {m : Mask} {s : Marked}
    (J : Finset I) (Y : I → Offset.Trace) (V : Offset.Trace)
    (A : ℕ → ℕ → ℕ → Bool → ℚ) (hs : Sound s q)
    (bound : ∀ n t c, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n, ∀ z,
      max 0 (splitTag u b m s.base.lit (n-t) t j z) ≤ A n t j z)
    (gate : ∀ n t, A n t (s.base.lit+n) true = 0)
    (safe : ∀ n t c y x, Reach s q n t c → n < k → ∀ j ≤ s.base.lit+n, ∀ z ≤ 1,
       (∀ i ∈ J, 0 ≤ Y i j n t c y x z) ∧
       ((j=s.base.lit+n → z=0) → (∑ i ∈ J,Y i j n t c y x z) ≤ V j n t c y x z)) :
    (∑ i ∈ J,Offset.taggedEstimate u k q b m s (Y i)) ≤ pairedStep s q k (current u b) A V := by
  unfold Offset.taggedEstimate pairedStep
  rw [planSum]
  apply planOrder (currentPos ..) hs
  intro n t c y x hc
  by_cases hk : n<k
  case neg => simp [Offset.mixedPrice,hk]
  simp only [Offset.mixedPrice,if_pos hk]
  have l := hc.fit.2.2
  have e : s.base.lit + (n-t) + t = s.base.lit+n := by omega
  refine le_trans (b := ∑ i ∈ J,∑ j ∈ range (s.base.lit+n+1),
    (A n t j false * Y i j n t c y x 0 + A n t j true * Y i j n t c y x 1)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have xu := pairedRoll (u:=u) (b:=b) (m:=m) (k:=s.base.lit) (l:=n-t) (t:=t)
      (A n t) (fun j z => Y i j n t c y x z) (fun j z => Y i j n t c y x z)
      (fun z j hj => bound n t c hc hk j (by omega) z)
      (fun j hj z hz => ⟨(safe n t c y x hc hk j (by omega) z hz).1 i hi,le_rfl⟩)
    rw [l,e] at xu
    exact xu
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have a := Nat.lt_succ_iff.mp (mem_range.mp hj)
  refine add_le_add (mul_le_mul_of_nonneg_left ((safe n t c y x hc hk j a 0 (by decide)).2
    (fun _ => rfl)) ((le_max_left ..).trans (bound n t c hc hk j a false))) ?_
  by_cases h : j=s.base.lit+n
  · simp [h,gate]
  exact mul_le_mul_of_nonneg_left ((safe n t c y x hc hk j a 1 le_rfl).2 (fun x => (h x).elim))
    ((le_max_left ..).trans (bound n t c hc hk j a true))
variable {u q k : ℕ} {A : PairCharges} {D : EndCharges}

def close (u k q : ℕ) (D : EndCharges) (s : Marked) (T : Offset.EndPrices) :=
  ∑ m : Mask, lastStep s q k (current u 8) (D m s.base.lit)
    (fun j n t c y x => max 0 (T m j n t c y x))

theorem closeBound (h : Accounts u q A D) {s : Marked} (hs : Sound s q)
    (J : Finset Band) (a : ℕ) (T : Offset.EndPrices) :
    (∑ i ∈ J, max 0 (Offset.finalPrice u k q s (Offset.light i a T))) ≤ close u k q D s T := by
  have hp (i : Band) : 0 ≤ Offset.finalPrice u k q s (Offset.light i a T) :=
    sum_nonneg fun _ _ => finishPositive ..
  simp only [max_eq_right (hp _)]
  unfold Offset.finalPrice close
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  refine lastMany J (fun i => Offset.light i a T m) _ _ hs ?_ ?_
  · exact fun n t c r _ j hj => h.last m _ _ _ r.1 r.fit.2.1 j hj
  intro n t c y x _ _ j _
  constructor
  · intro i _
    unfold Offset.light
    split
    · exact le_max_left ..
    exact le_rfl
  simp only [Offset.light,sum_ite_eq]
  split
  · exact le_rfl
  exact le_max_left ..

def pooled (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (Y : Offset.WordPrice) :=
  ∑ m ∈ first d, pairedStep s q k (current u 7) (A 7 m s.base.lit)
    (fun j n t c y x z => close u k q D (s.step j n t c z) (Y s m j n t c y x z))

theorem pooledBound (h : Accounts u q A D) {s : Marked} (hs : Sound s q)
    (J : Finset Band) (a : ℕ) (d : Fin 4) (Y : Offset.WordPrice) :
    (∑ i ∈ J, max 0 (Offset.matrixEnd u k q i d Y a s)) ≤ pooled u k q d A D s Y := by
  have hp (i : Band) : 0 ≤ ∑ m ∈ first d,Offset.taggedEstimate u k q 7 m s
      (Offset.nextPrice u k q i s m a Y) := sum_nonneg fun _ _ => pairPositive ..
  simp only [Offset.matrixEnd,max_eq_right (hp _),pooled]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  refine pairMany J (fun i => Offset.nextPrice u k q i s m a Y) _ _ hs ?_ (h.stop _ _ _) ?_
  · exact fun n t c r _ j hj z => h.safe 7 (by decide) m _ _ _ r.1 r.fit.2.1 j hj z
  intro n t c y x r _ j hj z hz
  exact ⟨fun _ _ => le_max_left ..,fun e => closeBound h (hs.advance r hj hz e)
    J (max a n) (Y s m j n t c y x z)⟩


def sweep (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (Y : Offset.WordPrice) : ℕ → Marked → ℚ
  | 0, s => pooled u k q d A D s Y
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    ChainRim.pairedStep s q k (current u b) (A b ∅ s.base.lit)
      fun j n t c z => sweep u k q d A D Y p (s.step j n t c z)

theorem sweepBound (h : Accounts u q A D) (J : Finset Band) (d : Fin 4) (Y : Offset.WordPrice)
    (p a : ℕ) {s : Marked} (hs : Sound s q) :
    (∑ i ∈ J, markedTotal u k q (Offset.matrixEnd u k q i d Y) p a s) ≤ sweep u k q d A D Y p s := by
  induction p generalizing s a with
  | zero => exact pooledBound h hs J a d Y
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    let F : Band → Trace := fun i j n t c z => markedTotal u k q (Offset.matrixEnd u k q i d Y)
        p (max a n) (s.step j n t c z)
    have hp (i : Band) := ChainRim.pairPositive u k q b ∅ s (F i)
    change (∑ i ∈ J, max 0 (taggedEstimate u k q b ∅ s (F i))) ≤ _
    simp only [max_eq_right (hp _)]
    rw [sweep]
    refine ChainRim.pairMany J F _ _ hs ?_ (h.stop _ _ _) ?_
    · exact fun n t c r _ j hj z => h.safe b (by unfold b; simp; omega) ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    refine ⟨?_,fun e => ih (max a n) (hs.advance r hj hz e)⟩
    intro i _
    unfold F
    cases p <;> rw [markedTotal] <;> exact le_max_left ..

def entry (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (Y : Offset.WordPrice)
    (i : ℕ) := if i=0 then 0 else sweep u k q d A D Y 7 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem entryBound (h : Accounts u q A D) (J : Finset Band) (d : Fin 4) (Y : Offset.WordPrice)
    {i : ℕ} (hi : i ≤ q) :
    (∑ j ∈ J,markedInitial u k q (Offset.matrixEnd u k q j d Y) i) ≤ entry u k q d A D Y i := by
  by_cases z : i=0
  · simp [markedInitial,entry,z]
  simp only [markedInitial,entry,if_neg z]
  exact sweepBound h J d Y 7 0 (by simp [Sound,Counts.size,hi])
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
def accountRate (A : ℕ → PairCharges) (D : EndCharges) (Y : Offset.Tables) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1)
      (entry (Event.width k) 26 (i.val+1) d (A (Event.width k)) D (Y k (i.val+1) d))

theorem accountBound (A : ℕ → PairCharges) (D : EndCharges)
    (h : ∀ u q, q ≤ 28 → Accounts u q (A u) D) (J : Finset Band) (Y : Offset.Tables) :
    (∑ j ∈ J,tableCost (Offset.directEstimate j Y)) ≤ tableCost (accountRate A D Y) := by
  have e : (∑ j ∈ J,tableCost (Offset.directEstimate j Y)) =
      tableCost (fun k i => ∑ j ∈ J,Offset.directEstimate j Y k i) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro k i
  unfold accountRate Offset.directEstimate taggedRate
  by_cases low : i.val+1 ≤ 2
  · simp [low]
  simp only [if_neg low]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact rootMany J _ _ (fun j => markedInitial _ _ _ (Offset.matrixEnd _ _ _ j d _)) _
    (fun _ hi => entryBound (h _ _ (by omega)) J d (Y k (i.val+1) d) hi)

