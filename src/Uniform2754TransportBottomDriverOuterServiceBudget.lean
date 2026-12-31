import Uniform2754TransportBottomDriverOuterServiceBill
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem preservedAt (i : Fin n) (z : Menu.Answer) :
    alive c ss U (Function.update d i z) i.val = alive c ss U d i.val := by
  have e (j : Fin n) (h : j.val < i.val) :
      mark c ss U (Function.update d i z) j ↔ mark c ss U d j := by
    have hne : j ≠ i := by intro eq; subst j;omega
    unfold mark
    rw [unaffected c ss U d i z j.val h.le,Function.update_of_ne hne]
  exact congrArg flag (propext (forall_congr' fun j => forall_congr' fun h => not_congr (e j h)))

theorem stepDiff (i : Fin n) :
    alive c ss U d i.val - alive c ss U d (i.val+1) =
      alive c ss U d i.val * flag (mark c ss U d i) := by
  let P := fun j => mark c ss U d j
  have eq : (∀ j : Fin n, j.val < i.val+1 → ¬P j) ↔
      (∀ j : Fin n, j.val < i.val → ¬P j) ∧ ¬P i := by
    constructor
    · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩
    intro h j hj
    by_cases e : j = i
    · exact e.symm ▸ h.2
    exact h.1 j (by omega)
  unfold P at eq
  unfold alive
  rw [eq]
  unfold flag
  split_ifs <;> norm_num <;> tauto
theorem oneOutput (i : Fin n) :
    (fair n).ev (fun d => alive c ss U d i.val) -
      (fair n).ev (fun d => alive c ss U d (i.val+1)) ≤
    (fair n).ev (fun d => alive c ss U d i.val * Menu.m) := by
  rw [←Short2755.Primary.RootGame.sub,fair_ev,fair_ev]
  simp only [stepDiff]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [resample i (fun t => alive c ss U t i.val * flag (mark c ss U t i))]
  refine sum_le_sum ?_
  intro t _
  simp only [preservedAt,mark,unaffected c ss U t i _ i.val le_rfl,
    Function.update_self,←mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (targetRate _) (intervalAt c ss U t i.val).1
#print axioms oneOutput
variable (b : Table)
def paid (j : ℕ) := if hj : j < n then price c ss d b U ⟨j,hj⟩ else 0
theorem paid_le (j : ℕ) : paid c ss U d b j ≤ Probe.ceiling := by
  unfold paid
  split
  · unfold price Adaptive.price
    split
    · exact le_rfl
    exact Action.middlePair.ni
  exact Action.middlePair.ni
def stage (n j : ℕ) : Frame (Tape n) where
  alarm t := ∑ k ∈ range j, paid c ss U t b k
  surv t := alive c ss U t j
  interval t := intervalAt c ss U t j
def process (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (fair n) x n where
  frame := stage c ss U b n
  initial := by
    simp only [stage,range_zero,sum_empty]
    exact RootGame.const _ _
  clean := by
    simp [stage,alive,flag,RootGame.const]
  step j hj := {
    g := fun t => paid c ss U t b j
    h := fun _ => Menu.m
    hidden := fun t => (paid_le c ss U t b j).trans Menu.exact_limits.2.2.1
    total := fun t => (add_le_add_left (paid_le c ss U t b j) Menu.m).trans
      (Menu.exact_limits.2.2.2.1.trans hx)
    guesses := by
      simp only [stage,sum_range_succ,RootGame.add,add_sub_cancel_left,le_refl]
    outputs := oneOutput c ss U ⟨j,hj⟩ }
theorem both (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    (fair n).ev (fun t => (∑ i, price c ss t b U i) + (1-alive c ss U t n)) ≤ cost x n := by
  apply (process c ss U b n x hx).pay lo hi
  intro t
  simp only [process,stage]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [paid,dif_pos (Fin.isLt _),le_refl]
#print axioms both
def combined : ℚ := loss c ss d b U + (1-alive c ss U d n)
theorem joint_budget (R : Table) (k : Place → Prop) (n : ℕ) (x : ℚ)
    (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    let S := accepted R c ss k
    (∑ U ∈ S, (fair n).ev (fun d => combined c ss U d b)) ≤ S.card * cost x n := by
  let S := accepted R c ss k
  dsimp only
  rw [←commuteEv]
  let f := fun (d : Tape n) (U : Table) => (∑ i, price c ss d b U i) + (1-alive c ss U d n)
  refine le_trans (b := (fair n).ev (fun d => ∑ U ∈ S, f d U)) (RootGame.mono _ ?_) ?_
  · intro t
    simp only [combined,f,sum_add_distrib]
    exact add_le_add_left (recover S (loss c ss t b) (fun U => ∑ i, price c ss t b U i)
      (charge R c ss t b k)) _
  rw [commuteEv]
  refine le_trans (sum_le_sum (g := fun _ => cost x n) (fun U _ => both c ss U b n x hx lo hi)) ?_
  rw [sum_const,nsmul_eq_mul]
#print axioms joint_budget
end Services
namespace Services
variable (mask : Table → Table → Mask) (f : Table → ℚ)
variable (n : ℕ)
def Covered : Prop := ∀ R k, (∀ U ∈ chunk mask R k, f U ≤ 0) ∨
  ∃ (sz : Sizes) (c : Common sz) (ss : Place → Spec sz) (b : Table),
    (∀ U ∈ surroundings R, actualMask c ss U = k ↔ mask R U = k) ∧
    ∀ U ∈ chunk mask R k, f U ≤ (fair n).ev (fun d => combined c ss U d b)
theorem global_bound (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (nn : 0 ≤ cost x n) (ok : Covered mask f n) :
    (counting Table).ev f ≤ cost x n := by
  apply total mask
  intro R k
  rcases ok R k with idle | ⟨sz,c,ss,b,active,cover⟩
  · exact (sum_nonpos idle).trans (mul_nonneg (Nat.cast_nonneg _) nn)
  have he : accepted R c ss k = chunk mask R k := by
    ext U
    simp only [accepted,chunk,sliceGood,mem_filter]
    exact and_congr_right (active U)
  have h := joint_budget c ss b R k n x hx lo hi
  dsimp only at h
  rw [he] at h
  exact (sum_le_sum cover).trans h
#print axioms global_bound
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (b : Table)
theorem low_both : 0 ≤ combined c ss U d b :=
  add_nonneg (low_input c ss Q U d b) (sub_nonneg.mpr (intervalAt c ss U d (Q-2)).2)
theorem clean (cp : Coupled c ss U d V) (ok : Passed c ss Q sk oracle V)
    (ext : OutsideOK c ss U d sk (oracle V)) (small : combined c ss U d b < 1) :
    Certified c ss Q sk oracle U d V := by
  have calm : quiet c ss U d b := by
    intro e
    unfold combined at small
    rw [e] at small
    exact (not_le.mpr small) (le_add_of_nonneg_right (sub_nonneg.mpr (intervalAt c ss U d (Q-2)).2))
  apply certify c ss Q sk oracle U d V (finish c ss Q sk oracle U d V b cp ok calm ext)
  have e : alive c ss U d (Q-2) = 0 ∨ alive c ss U d (Q-2) = 1 := by
    unfold alive flag
    split <;> simp
  rcases e with e|e
  · unfold combined at small
    rw [e,sub_zero] at small
    exact (not_le.mpr small (le_add_of_nonneg_left (low_input c ss Q U d b))).elim
  exact e
#print axioms clean
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
structure Events : Prop where
  nn : ∀ T ∈ S, ∀ t, 0 ≤ fee T t
  positive : ∀ T ∈ S, 0 < f T → f T ≤ 1 ∧ Passed c ss Q sk oracle T
  outside : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W →
    fee T t < f W → OutsideOK c ss T t sk (oracle W)
  terminal : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W →
    fee T t < f W → Certified c ss Q sk oracle T t W → False
theorem amount (b : Table) (events : Events c ss Q sk oracle S f fee) (e : U ∈ S) (g : V ∈ S)
    (cp : Coupled c ss U d V) : f V ≤ combined c ss U d b + fee U d := by
  by_cases charged : f V ≤ fee U d
  · exact charged.trans (le_add_of_nonneg_left (low_both c ss Q U d b))
  have high := lt_of_not_ge charged
  have nn := events.nn U e d
  obtain ⟨hi,win⟩ := events.positive V g (nn.trans_lt high)
  by_cases small : combined c ss U d b < 1
  · exact (events.terminal U e d V g cp high
      (clean c ss Q sk oracle U d V b cp win (events.outside U e d V g cp high) small)).elim
  exact (hi.trans (le_of_not_gt small)).trans (le_add_of_nonneg_right nn)
theorem event_bound (b : Table) (events : Events c ss Q sk oracle S f fee)
    (op : Exchange.OpenOn S (fun T => assignment c ss T (Q-2))) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair (Q-2)).ev (fun t => combined c ss T t b + fee T t) := by
  refine averageCompare S (fun T => assignment c ss T (Q-2)) op f
    (fun T t => combined c ss T t b + fee T t) ?_
  intro T e t W g same copied
  exact amount c ss Q sk oracle T t W S f fee b events e g ⟨same,copied⟩
theorem chargedBound (b R : Table) (k : Mask)
    (events : Events c ss Q sk oracle (accepted R c ss k) f fee)
    (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q fee T)) ≤ A.card * cost x (Q-2) := by
  dsimp only
  have h := event_bound c ss Q sk oracle (accepted R c ss k) f fee b events (opened c ss R k (Q-2))
  simp only [RootGame.add,sum_add_distrib] at h
  rw [sum_sub_distrib,sub_le_iff_le_add]
  exact h.trans (add_le_add (joint_budget c ss b R k _ x hx lo hi) le_rfl)
#print axioms chargedBound
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
