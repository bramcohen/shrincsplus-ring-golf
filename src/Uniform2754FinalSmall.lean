import Uniform2754FinalStrong
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
def score (u : Spec) (xs : List Answer) (j : Place) :=
  odds u.m * u.m.law.wt j * volume (Census.tier j) (Wide.Scan2754.gathered xs j)

theorem fresh (u : Spec) (xs : List Answer) :
    price u.game xs = max Alt131.c (∑ j, score u xs j) := by
  let f := fun j x => if Event.onSet (Census.tier j) (Wide.Scan2754.gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h : chance (Draw2754.dist u.m u.t) (Wide.Scan2754.event xs) = Draw2754.conditionalDraw u.m u.t f := by
    obtain ⟨lo,_,e⟩ := chance_ok (Draw2754.dist u.m u.t) (Wide.Scan2754.event xs)
    have Draw2754.pos' : 0 ≤ Draw2754.conditionalDraw u.m u.t f := by
      rw [draw_eq]
      exact sum_nonneg fun j _ => mul_nonneg (u.m.law.pos j) (umean_nonneg (hf j))
    apply Rat.cast_injective (α:=ℝ)
    apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr Draw2754.pos')).mp
    rw [e,←Draw2754.law_draw u.m u.t f hf]
    apply congrArg (expectedValue _)
    funext x
    by_cases v : Wide.Scan2754.event xs x
    · rw [ind_of v]
      unfold Wide.Scan2754.event at v
      simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
    · rw [ind_of_not v]
      unfold Wide.Scan2754.event at v
      simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]
  change max Alt131.c (chance (Draw2754.pass u.m u.t) (· = true)*chance (Draw2754.dist u.m u.t) (Wide.Scan2754.event xs)) = _
  rw [Draw2754.pass_prob,h,draw_eq,Law.ev,mul_sum]
  simp only [score,volume,f,mul_assoc]

theorem price_batch (u : Spec) (xs : List Answer) (j : Place) :
    score u xs j = Wide.Scan2754.collect (fun _ H => odds u.m * u.m.law.wt j * share (Census.tier j) (H j))
      xs (fun _ => 0) default := by
  simp only [share_eq]
  exact (Wide.Scan2754.collect_start j (fun S => odds u.m * u.m.law.wt j * volume (Census.tier j) S) xs).symm

local notation "w" => Sm.w
variable {Msg : Type} [DecidableEq Msg] (u : Spec) (adv : Adv Salt Msg Answer) (q : ℕ)
local notation "U" => sample u.game adv q q w
def marked (i : (U).I) (k : ℕ) := Xk Wide.Scan2754.event (((U).out i).1.take q) ((U).out i).2.1 k

theorem one_mark (k : ℕ) (hk : k < Sm.w.cap) :
    (U).law.ev (fun i => if marked u adv q i k then 1 else 0) ≤ average u.key (min q q+Sm.w.cap) := by
  let z (b e : List Answer) := if Xk Wide.Scan2754.event (b.take q) e k then (1:ℚ) else 0
  have eq := (U).lift (fun t => z t.1 t.2.1) (fun _ => by unfold z;split <;> norm_num)
  have flag (b e : List Answer) :
      ENNReal.ofReal (z b e : ℝ) = ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
        (Xk Wide.Scan2754.event (b.take q) e k) := by
    unfold z
    split
    next h => rw [ind_of h]; norm_num
    next h => rw [ind_of_not h]; norm_num
  simp only [blind,expectedValue_bind,expectedValue_pure,flag,ev_const] at eq
  have le := prefixOmitted (config u.game) Wide.Scan2754.event Wide.Scan2754.event_mono q q Sm.w.cap k hk
  have cm := cov_mean u (min q q+Sm.w.cap)
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (avg_nn u _))).mp
    (eq.le.trans (le.trans cm.le)))

theorem all_marks (m : ℕ) (hm : m ≤ Sm.w.cap) :
    (U).law.ev (PrefixMean.marks (marked u adv q) m) ≤ m * average u.key (min q q+Sm.w.cap) := by
  unfold PrefixMean.marks Law.ev
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k h => one_mark u adv q k (lt_of_lt_of_le (mem_range.mp h) hm)) ?_
  simp
def tracks (i : (U).I) := ((U).out i).1 ++ ((U).out i).2.1
theorem dens_mean [Fintype Msg] :
    (U).law.ev (fun i => density u (tracks u adv q i)) = average u.key (q+Sm.w.cap) := by
  have e := blindTapeLaw (2^26) (Draw2754.pass u.m u.t) (Draw2754.dist u.m u.t) u.oth adv q q Sm.w.cap
    (density u) (dens_nn u)
  have cm := cov_mean u (q+Sm.w.cap)
  rw [ev_congr_S (sampleList_append (Draw2754.dist u.m u.t) q Sm.w.cap).symm,
    funext (cov_now u)] at cm
  simp only [expectedValue_bind,expectedValue_pure] at cm
  have nn : 0 ≤ (U).law.ev (fun i => density u (tracks u adv q i)) :=
    sum_nonneg fun i _ => mul_nonneg ((U).law.pos i) (dens_nn _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr nn) (Rat.cast_nonneg.mpr (avg_nn u _))).mp (e.trans cm))

local notation "C" => tapeCount (2^26) (Draw2754.pass u.m u.t) (Draw2754.dist u.m u.t) u.oth adv q q 8
local notation "M" => PrefixMean.marks (marked u adv q) 8
theorem leavePay [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (fun i => leave Wide.Scan2754.event q 8 ((U).out i).1 ((U).out i).2.1
      ((U).out i).2.2.core.early.length) ≤ 16 * average u.key (q+8)+1/2^344 := by
  let flag := fun (i : (U).I) k =>
    Xk Wide.Scan2754.event (((U).out i).1.take q) ((U).out i).2.1 k
  refine (RootGame.mono _ (g:=fun i => 2 * (M) i + (((C).n i).choose 8:ℚ)) ?_).trans ?_
  · intro i
    unfold leave
    split
    next e =>
      have t : 8 < (C).n i := e
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (PrefixMean.markPos flag 8 i))
        (by exact_mod_cast Nat.choose_pos t.le)
    next e =>
      exact le_add_of_le_of_nonneg (PrefixMean.markPaid C flag 8 i (le_of_not_gt e))
        (Nat.cast_nonneg _)
  rw [RootGame.add, RootGame.mul]
  refine add_le_add ?_ (PrefixMean.eight C (by omega))
  have m := all_marks u adv q 8 le_rfl
  simp only [min_self,Nat.cast_ofNat,show Sm.w.cap = 8 from rfl] at m
  rw [show (16:ℚ) = 2*8 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left m (by norm_num)
#print axioms leavePay
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
