import Uniform2754FinalPSmall
import Uniform2754DrawPBatch
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

theorem conditioned (P : _root_.Alias29.U2754.DigestP.Point) (m : Mask (Fin 512))
    (t : _root_.Alias29.U2754.DigestP.Carry P) (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (Draw2754P.conditionalDraw P m t) g n (fun _ => 0) default =
    roll m.law (fun u => umean (Body u) (g u)) n (fun _ => 0) := by
  have eq (f : Place → Ticket → ℚ) :
      Draw2754P.conditionalDraw P m t f = 1*m.law.ev (fun j => umean Ticket (f j)) := by
    rw [Draw2754P.draw_eq,one_mul]
  simpa only [one_pow,one_mul] using batchStart _ _ _ eq g n

def atPlace (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (xs : List Answer) :=
  volume (Census.tier j) (Wide.Scan2754P.gathered P xs j)
theorem marginal_eq (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (xs : List Answer) :
    Draw2754P.collect P (marginal j) xs (fun _ => 0) default = atPlace P j xs := by
  unfold marginal
  simp only [share_eq]
  exact Wide.Scan2754P.collect_start P j (fun S => volume (Census.tier j) S) xs

variable {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P)
def density (xs : List Answer) := u.m.law.ev fun j => atPlace P j xs
theorem dens_nn (xs : List Answer) : 0 ≤ density u xs :=
  sum_nonneg fun j _ => mul_nonneg (u.m.law.pos _) (umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)

theorem cov_now (xs : List Answer) :
    cov (config u.game) (Wide.Scan2754P.event P) xs = ENNReal.ofReal (density u xs:ℝ) := by
  let f := fun j x => if Event.onSet (Census.tier j) (Wide.Scan2754P.gathered P xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h := Draw2754P.law_draw P u.m u.t f hf
  rw [Draw2754P.draw_eq] at h
  refine Eq.trans ?_ h
  unfold cov
  apply congrArg (expectedValue (Draw2754P.dist P u.m u.t))
  funext x
  by_cases v : Wide.Scan2754P.event P xs x
  · rw [ind_of v]; unfold Wide.Scan2754P.event at v
    simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
  · rw [ind_of_not v]; unfold Wide.Scan2754P.event at v
    simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]

theorem marginal_mean (j : Place) (n : ℕ) :
    batch (Draw2754P.conditionalDraw P u.m u.t) (marginal j) n (fun _ => 0) default =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
  rw [conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first u.m.law j (full (Census.tier j)) n (fun _ => 0)

theorem average_eq (n : ℕ) (s : Sample (sampleList (Draw2754P.dist P u.m u.t) n)) :
    s.law.ev (fun i => density u (s.out i)) = average u.key n := by
  have e (j : Place) : s.law.ev (fun i => atPlace P j (s.out i)) =
      Distinct.single (u.m.law.wt j) (full (Census.tier j)) n 0 := by
    have hn (c H) : 0 ≤ marginal j c H := share_nn _ _
    have r := Draw2754P.collect_law P u.m u.t (marginal j) hn n (fun _ => 0) default
    simp only [marginal_eq] at r
    have a (xs) : 0 ≤ atPlace P j xs :=
      umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl
    have b := (s.lift (atPlace P j) a).trans r
    exact (Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr (sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (a _)))
      (Rat.cast_nonneg.mpr (Draw2754P.batch_nn P u.m u.t _ hn _ _ _))).mp b)).trans (marginal_mean u j n)
  unfold average density Spec.key
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←e j,Law.ev,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_nn (n : ℕ) : 0 ≤ average u.key n := by
  let s := Classical.choice (represented (sampleList (Draw2754P.dist P u.m u.t) n))
  rw [←average_eq u n s]
  exact sum_nonneg fun i _ => mul_nonneg (s.law.pos i) (dens_nn _ _)

theorem cov_mean (n : ℕ) :
    expectedValue (sampleList (Draw2754P.dist P u.m u.t) n)
      (cov (config u.game) (Wide.Scan2754P.event P)) =
      ENNReal.ofReal (average u.key n:ℝ) := by
  let s := Classical.choice (represented (sampleList (Draw2754P.dist P u.m u.t) n))
  rw [←average_eq u n s,s.lift (density u) (dens_nn u),funext (cov_now u)]

local notation "w" => Sm.w
variable {Msg : Type} [DecidableEq Msg] (adv : Adv Salt Msg Answer) (q : ℕ)
local notation "U" => sample u.game adv q q w
def marked (i : (U).I) (k : ℕ) := Xk (Wide.Scan2754P.event P) (((U).out i).1.take q) ((U).out i).2.1 k

theorem one_mark (k : ℕ) (hk : k < Sm.w.cap) :
    (U).law.ev (fun i => if marked u adv q i k then 1 else 0) ≤ average u.key (min q q+Sm.w.cap) := by
  let z (b e : List Answer) := if Xk (Wide.Scan2754P.event P) (b.take q) e k then (1:ℚ) else 0
  have eq := (U).lift (fun t => z t.1 t.2.1) (fun _ => by unfold z;split <;> norm_num)
  have flag (b e : List Answer) :
      ENNReal.ofReal (z b e : ℝ) = ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
        (Xk (Wide.Scan2754P.event P) (b.take q) e k) := by
    unfold z
    split
    next h => rw [ind_of h]; norm_num
    next h => rw [ind_of_not h]; norm_num
  simp only [blind,expectedValue_bind,expectedValue_pure,flag,ev_const] at eq
  have le := prefixOmitted (config u.game) (Wide.Scan2754P.event P) (Wide.Scan2754P.event_mono P)
    q q Sm.w.cap k hk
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
  have e := blindTapeLaw (2^26) (Draw2754P.pass P u.m u.t) (Draw2754P.dist P u.m u.t) u.oth adv q q
    Sm.w.cap (density u) (dens_nn u)
  have cm := cov_mean u (q+Sm.w.cap)
  rw [ev_congr_S (sampleList_append (Draw2754P.dist P u.m u.t) q Sm.w.cap).symm,
    funext (cov_now u)] at cm
  simp only [expectedValue_bind,expectedValue_pure] at cm
  have nn : 0 ≤ (U).law.ev (fun i => density u (tracks u adv q i)) :=
    sum_nonneg fun i _ => mul_nonneg ((U).law.pos i) (dens_nn _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr nn) (Rat.cast_nonneg.mpr (avg_nn u _))).mp (e.trans cm))

local notation "C" => tapeCount (2^26) (Draw2754P.pass P u.m u.t) (Draw2754P.dist P u.m u.t) u.oth adv q q 8
local notation "M" => PrefixMean.marks (marked u adv q) 8
theorem leavePay [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (fun i => leave (Wide.Scan2754P.event P) q 8 ((U).out i).1 ((U).out i).2.1
      ((U).out i).2.2.core.early.length) ≤ 16 * average u.key (q+8)+1/2^344 := by
  let flag := fun (i : (U).I) k =>
    Xk (Wide.Scan2754P.event P) (((U).out i).1.take q) ((U).out i).2.1 k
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
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
