import Alias29ExternalPrice
import RootPrefixActual
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open Distinct
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
section
def full (k : Fin 3) (n : ℕ) := umean (Bucket n) (share k)

theorem share_nn (k : Fin 3) {n : ℕ} (z : Bucket n) : 0 ≤ share k z := by
  exact umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
theorem full_nn (k : Fin 3) (n : ℕ) : 0 ≤ full k n := umean_nonneg (share_nn _)
theorem full_zero (k : Fin 3) : full k 0 = 0 := by
  have no (b : Bucket 0) (x : Ticket) : ¬Event.covered k b x := by
    rintro ⟨_,⟨i,_⟩,_⟩
    exact Fin.elim0 i
  simp [full,share,no,umean]
theorem point_mono (k : Fin 3) {n : ℕ} (b : Bucket n) (x : Ticket) :
    share k b ≤ share k (Batch.append n (b,x)) := by
  unfold share umean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro t _
  by_cases h : Event.covered k b t
  · have v := Event.monotone k b (Batch.append n (b,x)) t (fun i => ⟨i.castSucc,
      by change Fin.snoc (α:=fun _ => Ticket) b x i.castSucc = b i;simp⟩) h
    rw [if_pos h,if_pos v]
  · rw [if_neg h];exact ite_nonneg zero_le_one le_rfl

theorem full_inc (k : Fin 3) (n : ℕ) : full k n ≤ full k (n+1) := by
  unfold full
  rw [←appended n,←umean_prod_fst (B:=Ticket)]
  unfold umean
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun x _ => point_mono _ _ _

def average (u : Key) (n : ℕ) := u.m.law.ev fun j =>
    Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0

theorem folded_at (u : Key) (k : Fin 3) (p : ℚ) (hp : p = Reweighted.rate u.m.weight k)
    (m n : ℕ) (le : m ≤ n) (ub : n ≤ 2^40+71761947897) :
    n * Distinct.single p (full k) m 0 ≤ m * 16 * Distinct.single p (full k) n 0 := by
    subst p
    obtain ⟨hl,hu⟩ := u.m.limits
    have safe := (Reweighted.control hl hu k).1
    have freq : ∀ k : Fin 3, 0 < Reweighted.rate Z k ∧
        1 + ((2^40+71761947897:ℕ):ℚ)*Reweighted.rate Zm k ≤ 16 := by decide +kernel
    have h := safe.hi.trans (by norm_num : (1:ℚ)/2 ≤ 1)
    have pos := (freq k).1.trans_le (Reweighted.control hl hu k).2.1
    have factor : 1 + (n:ℚ)*Reweighted.rate u.m.weight k ≤ 16 := by
      refine le_trans ?_ (freq k).2
      apply add_le_add le_rfl
      apply mul_le_mul (by exact_mod_cast ub) _ pos.le (by positivity)
      exact div_le_div_of_nonneg_left (Reweighted.slotPos _) (by decide +kernel) hl
    have nn (a b : ℕ) : 0 ≤ Distinct.single (Reweighted.rate u.m.weight k)
        (full k) a b := by
      induction a generalizing b with
      | zero => exact full_nn _ _
      | succ a ih =>
        rw [Distinct.single]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (ih _)) (mul_nonneg pos.le (ih _))
    exact (PrefixMean.thin h (full_zero _) (monotone_nat_of_le_succ (full_inc _)) pos le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor (by positivity)) (nn _ _))

theorem dead (u : Key) (j : Place) (mem : j ∉ u.m.allowed) : u.m.law.wt j = 0 := by
  have e : u.m.ticket j = 0 := if_neg mem
  exact (congrArg (fun x : ℕ => (x:ℚ)/u.m.mass) e).trans (by rw [Nat.cast_zero,zero_div])

theorem vanished (p x y : ℚ) (h : p=0) : p*x ≤ p*y := by rw [h,zero_mul,zero_mul]

theorem folded (u : Key) (m n : ℕ) (le : m ≤ n) (ub : n ≤ 2^40+71761947897) :
    n * average u m ≤ m * 16 * average u n := by
  unfold average Law.ev
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  dsimp only
  rw [mul_left_comm _ (u.m.law.wt j),mul_left_comm ((m:ℚ)*16) (u.m.law.wt j)]
  by_cases mem : j ∈ u.m.allowed
  · apply mul_le_mul_of_nonneg_left _ (u.m.law.pos j)
    exact folded_at u _ _ (Census.Mask.exactRate u.m j mem) _ _ le ub
  · exact vanished _ _ _ (dead u j mem)
#print axioms folded
end

variable (u : Key)
def atPlace (j : Place) (xs : List Answer) := volume (Census.tier j) (gathered xs j)
def density (xs : List Answer) := u.m.law.ev fun j => atPlace j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density u xs :=
  sum_nonneg fun j _ => mul_nonneg (u.m.law.pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config u.model.game) event xs = ENNReal.ofReal (density u xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := law_draw u.m u.t f hf
  rw [draw_eq] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (dist u.m u.t))
  funext x
  by_cases v : event xs x
  · rw [ind_of v]; unfold event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

def marginal (j : Place) (c : Place → ℕ) (H : Body c) := share (Census.tier j) (H j)
theorem marginal_eq (j : Place) (xs : List Answer) :
    collect (marginal j) xs (fun _ => 0) default = atPlace j xs := by
  unfold marginal
  simp only [share_eq]
  exact collect_start _ _ _

theorem marginal_mean (j : Place) (n : ℕ) :
    batch (Load.conditionalDraw u.m u.t) (marginal j) n (fun _ => 0) default =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
  rw [Load.conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first u.m.law j (full (Census.tier j)) n (fun _ => 0)

theorem average_eq (n : ℕ) (s : Sample (sampleList (dist u.m u.t) n)) :
    s.law.ev (fun i => density u (s.out i)) = average u n := by
  have e (j : Place) : s.law.ev (fun i => atPlace j (s.out i)) =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := collect_law u.m u.t (marginal j) hn n (fun _ => 0) default
    simp only [marginal_eq] at r
    have a (xs) : 0 ≤ atPlace j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (atPlace j) a).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (a _)))
      (Rat.cast_nonneg.mpr (batch_nn u.m u.t _ hn _ _ _))).mp b)).trans (marginal_mean u j n)
  unfold average density
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_nn (n : ℕ) : 0 ≤ average u n := by
  let s := Classical.choice (represented (sampleList (dist u.m u.t) n))
  rw [←average_eq u n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (dist u.m u.t) n) (cov (config u.model.game) event) =
      ENNReal.ofReal (average u n:ℝ) := by
  let s := Classical.choice (represented (sampleList (dist u.m u.t) n))
  rw [←average_eq u n s,s.lift (density u) (dens_nn u),funext (cov_now u)]
#print axioms cov_mean
end
end Short2755.Primary.RootGame.Alias29.External
