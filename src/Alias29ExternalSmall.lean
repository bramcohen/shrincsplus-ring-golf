import Alias29ExternalClose
import RootFundShort
namespace Short2755.Primary.RootGame.Alias29.External.Sm
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q L : ℕ)
def w : Row := { tightG with cap := 8 }
theorem atMost (P : Prm Salt Answer) (l l' : ℕ) (s : St Salt Msg Answer)
    (hl : min q l = min q l') :
    run P adv q l s = run P adv q l' s := by
  induction q generalizing l l' adv s with
  | zero => cases adv <;> rfl
  | succ q ih =>
    cases adv with
    | done => rfl
    | hq r m k =>
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)
    | sign m k =>
      cases l <;> cases l' <;> try omega
      · rfl
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)
    | other k =>
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)

theorem capped (P : Prm Salt Answer) (h : q ≤ L) :
    detGame P adv q L = detGame P adv q q := by
  unfold detGame
  rw [atMost adv q P L q _ (by simp [h])]

theorem emptyGame (P : Prm Salt Answer) (covered : List Answer → Answer → Prop) :
    Pr[detBad covered | detGame P adv 0 L] = 0 := by
  have h : run P adv 0 L (initSt [] []) = pure (initSt [] []) := by cases adv <;> rfl
  rw [probEvent_eq_ev_ind,detGame,h,expectedValue_bind,expectedValue_pure,expectedValue_pure]
  apply ind_of_not
  simp [detBad,advSeen,initSt,emptyCore]
#print axioms capped
local notation "U" => sample u.model.game adv q q w
def marked (i : (U).I) (k : ℕ) := Xk event (((U).out i).1.take q) ((U).out i).2.1 k

theorem one_mark (k : ℕ) (hk : k < w.cap) :
    (U).law.ev (fun i => if marked u adv q i k then 1 else 0) ≤ average u (min q q+w.cap) := by
  let z (b e : List Answer) := if Xk event (b.take q) e k then (1:ℚ) else 0
  have eq := (U).lift (fun t => z t.1 t.2.1) (fun _ => by unfold z;split <;> norm_num)
  have flag (b e : List Answer) :
      ENNReal.ofReal (z b e : ℝ) = ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
        (Xk event (b.take q) e k) := by
    unfold z
    split
    next h => rw [ind_of h]; norm_num
    next h => rw [ind_of_not h]; norm_num
  simp only [blind,expectedValue_bind,expectedValue_pure,flag,ev_const] at eq
  have le := prefixOmitted (config u.model.game) event event_mono q q w.cap k hk
  have cm := cov_mean u (min q q+w.cap)
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (avg_nn u _))).mp
    (eq.le.trans (le.trans cm.le)))

theorem all_marks (m : ℕ) (hm : m ≤ w.cap) :
    (U).law.ev (PrefixMean.marks (marked u adv q) m) ≤ m * average u (min q q+w.cap) := by
  unfold PrefixMean.marks Law.ev
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k h => one_mark u adv q k (lt_of_lt_of_le (mem_range.mp h) hm)) ?_
  simp
def tracks (i : (U).I) := ((U).out i).1 ++ ((U).out i).2.1
theorem dens_mean [Fintype Msg] :
    (U).law.ev (fun i => density u (tracks u adv q i)) = average u (q+w.cap) := by
  have e := blindTapeLaw (2^26) (pass u.m u.t) (dist u.m u.t) u.oth adv q q w.cap
    (density u) (dens_nn u)
  have cm := cov_mean u (q+w.cap)
  rw [ev_congr_S (sampleList_append (dist u.m u.t) q w.cap).symm,
    funext (cov_now u)] at cm
  simp only [expectedValue_bind,expectedValue_pure] at cm
  have nn : 0 ≤ (U).law.ev (fun i => density u (tracks u adv q i)) :=
    sum_nonneg fun i _ => mul_nonneg ((U).law.pos i) (dens_nn _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr nn) (Rat.cast_nonneg.mpr (avg_nn u _))).mp (e.trans cm))

local notation "C" => tapeCount (2^26) (pass u.m u.t) (dist u.m u.t) u.oth adv q q 8
local notation "M" => PrefixMean.marks (marked u adv q) 8
theorem leavePay [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (fun i => leave event q 8 ((U).out i).1 ((U).out i).2.1
      ((U).out i).2.2.core.early.length) ≤ 16 * average u (q+8)+1/2^344 := by
  let flag := fun (i : (U).I) k =>
    Xk event (((U).out i).1.take q) ((U).out i).2.1 k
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
  simp only [min_self,Nat.cast_ofNat,show w.cap = 8 from rfl] at m
  rw [show (16:ℚ) = 2*8 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left m (by norm_num)
#print axioms leavePay
end
end Short2755.Primary.RootGame.Alias29.External.Sm

-- rss41004
