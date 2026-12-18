import Uniform2754ChainRimAction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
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

def lift (n : ℕ) (a : ℚ) (F : ℕ → ℚ) (i : ℕ) :=
  scan n (Cohorts.unit n a) (fun j => F (i+j))

theorem liftZero (a : ℚ) (F : ℕ → ℚ) : lift 0 a F = F := by
  funext i
  simp [lift,scan,Cohorts.unit]

theorem liftSucc (n : ℕ) (a : ℚ) (F : ℕ → ℚ) (i : ℕ) :
    lift (n+1) a F i = lift n a F i + a * lift n a F (i+1) := by
  unfold lift scan Cohorts.unit
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,add_zero]
  rw [add_assoc,add_comm _ (_ + _)]
  congr 1
  · conv_rhs =>
      rw [sum_range_succ' _ n]
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,add_zero]
    rw [sum_range_succ]
    simp [Nat.choose_succ_self]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_succ,show i+(j+1)=i+1+j by omega]
  ring

theorem liftNonneg {a : ℚ} {F : ℕ → ℚ} (n : ℕ) (ha : 0≤a) (h : ∀ i,0 ≤ F i) :
    ∀ i,0 ≤ lift n a F i :=
  fun _ => scanNN (fun _ => by unfold Cohorts.unit; positivity) (fun _ => h _)

theorem liftOrder {a : ℚ} {F G : ℕ → ℚ} (n : ℕ) (ha : 0≤a) (h : ∀ i,F i ≤ G i) :
    ∀ i,lift n a F i ≤ lift n a G i :=
  fun _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (by unfold Cohorts.unit; positivity)

theorem liftRate {a b : ℚ} {F : ℕ → ℚ} (n : ℕ) (ha : 0≤a) (hb : a≤b) (h : ∀ i,0 ≤ F i) :
    ∀ i,lift n a F i ≤ lift n b F i :=
  fun _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb _) (by positivity)) (h _)

theorem liftSwap (n m : ℕ) (a b : ℚ) (F : ℕ → ℚ) :
    lift n a (lift m b F) = lift m b (lift n a F) := by
  funext i
  simp only [lift,scan,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [show i+k+j=i+j+k by omega,mul_left_comm]

theorem liftPlus (n m : ℕ) (a : ℚ) (F : ℕ → ℚ) :
    lift n a (lift m a F) = lift (n+m) a F := by
  induction n with
  | zero => simp [liftZero]
  | succ n ih =>
    funext i
    rw [liftSucc,ih,Nat.succ_add,liftSucc]

def banded (n t : ℕ) (F : ℕ → ℚ) := lift t 4 (lift (n-t) 2 F) 0

theorem bump {n t : ℕ} (ht : t<n) {F : ℕ → ℚ} (h : ∀ i,0 ≤ F i) :
    banded n t F ≤ banded n (t+1) F := by
  unfold banded
  have e : n-t=1+(n-(t+1)) := by omega
  rw [e,←liftPlus,←liftPlus t 1]
  exact liftOrder _ (by norm_num) (liftRate _ (by norm_num) (by norm_num)
    (liftNonneg _ (by norm_num) h)) _

theorem liftExtend {m n : ℕ} (hm : m ≤ n) {F : ℕ → ℚ} (h : ∀ i,0 ≤ F i) :
    ∀ i, lift m 2 F i ≤ lift n 2 F i := by
  intro i
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm)) ?_) ?_
  · intro j _ _
    exact mul_nonneg (by unfold Cohorts.unit; positivity) (h _)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose j hm)) (by positivity)) (h _)

theorem planCollapse {q : ℕ} {s : Marked} {rate : ℚ} (hs : Sound s q)
    (ha : 0≤rate) (hb : rate ≤ 2) {F : ℕ → ℚ} (h : ∀ i,0≤F i) :
    planned s (q-s.base.size) rate (fun n _ _ => F n) ≤
      banded (q-s.base.lit) (min (q-s.base.lit) 2) F := by
  let C := q-s.base.size
  let B := s.base.two-s.two
  let D := s.base.three-s.three
  let t := s.two+s.three
  let N := q-s.base.lit
  have eq : planned s C rate (fun n _ _ => F n) =
    lift s.two 4 (lift B 2 (lift s.three 4 (lift D 2 (lift C rate F)))) 0 := by
    simp only [planned,dualScan,lift,scan,B,D,zero_add,Nat.add_assoc]
  have fit : B+(D+C) ≤ N-t ∧ t ≤ min N 2 := by
    simp only [Sound,C,B,D,t,N,Counts.size] at *
    omega
  rw [eq]
  refine le_trans (liftOrder _ (by norm_num) (liftOrder _ (by norm_num)
    (liftOrder _ (by norm_num) (liftOrder _ (by norm_num) (liftRate C ha hb h)))) _) ?_
  rw [liftPlus D C, liftSwap B s.three, liftPlus B, liftPlus s.two]
  refine le_trans (b := banded N t F) (liftOrder _ (by norm_num) (liftExtend fit.1 h) _) ?_
  have step : ∀ m, t ≤ m → m ≤ N → banded N t F ≤ banded N m F := by
    intro m lo hi
    induction m,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (bump hi h)
  exact step _ fit.2 (min_le_left ..)

theorem smallCurrent {u : ℕ} (hu : Width u) (b : Fin 11) : current u b ≤ 2 := by
  rcases hu with rfl|rfl|rfl <;> fin_cases b <;> decide +kernel

def fallback (q k live : ℕ) (M : ℕ → ℕ → ℚ) (F : ℕ → ℚ) :=
  banded (q-live) (min (q-live) 2) fun n =>
    if n<k then ∑ j ∈ range (live+n+1),M n j * F j else 0

theorem fallbackBound {u q k : ℕ} {s : Marked} {w : Fin 11} (hu : Width u)
    (hs : Sound s q) {A : PairCharges} {D : EndCharges} (h : Accounts u q A D)
    (hw : w.val<8) {V : Marked → ℚ} {F : ℕ → ℚ} {M : ℕ → ℕ → ℚ}
    (pos : ∀ j,0 ≤ F j) (price : ∀ r,Sound r q → V r ≤ F r.base.lit)
    (mn : ∀ n j,0 ≤ M n j)
    (upper : ∀ n t, t ≤ n → s.base.lit+n ≤ q → n < k → ∀ j ≤ s.base.lit+n,
      A w ∅ s.base.lit n t j false + A w ∅ s.base.lit n t j true ≤ M n j) :
    pairedStep s q k (current u w) (A w ∅ s.base.lit)
      (fun j n t c z => V (s.step j n t c z)) ≤ fallback q k s.base.lit M F := by
  unfold fallback pairedStep
  refine le_trans ?_ (planCollapse hs (currentPos u w) (smallCurrent hu w) ?_)
  · apply planOrder (currentPos ..) hs
    intro n t c r
    split
    case isFalse => exact le_rfl
    rename_i small
    apply sum_le_sum
    intro j hj
    have a := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have nz (z : Bool) := (le_max_left ..).trans (h.safe w hw ∅ _ _ _ r.1 r.fit.2.1 j a z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper n t r.1 r.fit.2.1 small j a) (pos j))
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (price _ (hs.advance r a (by decide) (fun _ => rfl)))
      (nz false)) ?_
    by_cases e : j = s.base.lit+n
    · simp [e,h.stop]
    exact mul_le_mul_of_nonneg_left (price _ (hs.advance r a le_rfl (fun z => (e z).elim)))
      (nz true)
  intro n
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (mn ..) (pos _)
  exact le_rfl

