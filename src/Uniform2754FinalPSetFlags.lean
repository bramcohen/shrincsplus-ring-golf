import Uniform2754FinalPSetOmit
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData) {Msg : Type} [DecidableEq Msg]
  (u : Input P) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game P a u) adv q (2^40) w
def marked (i : (U).I) (k : ℕ) := Xk (event P) (((U).out i).1.take q) ((U).out i).2.1 k

theorem one_mark (k : ℕ) (hk : k < w.cap) :
    (U).law.ev (fun i => if marked P a u adv q w i k then 1 else 0) ≤ mean a (min q (2^40)+w.cap) := by
  let z (b e : List Answer) := if Xk (event P) (b.take q) e k then (1:ℚ) else 0
  have eq := (U).lift (fun t => z t.1 t.2.1) (fun _ => by unfold z;split <;> norm_num)
  have flag (b e : List Answer) :
      ENNReal.ofReal (z b e : ℝ) = ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
        (Xk (event P) (b.take q) e k) := by
    unfold z
    split
    next h => rw [ind_of h]; norm_num
    next h => rw [ind_of_not h]; norm_num
  simp only [blind,expectedValue_bind,expectedValue_pure,flag,ev_const] at eq
  have le := prefixOmitted (config (game P a u)) (event P) (event_mono P) q (2^40) w.cap k hk
  have cm := cov_mean P a u (min q (2^40)+w.cap)
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (avg_nn P a u.t _))).mp
    (eq.le.trans (le.trans cm.le)))

theorem all_marks (m : ℕ) (hm : m ≤ w.cap) :
    (U).law.ev (PrefixMean.marks (marked P a u adv q w) m) ≤ m * mean a (min q (2^40)+w.cap) := by
  unfold PrefixMean.marks Law.ev
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k h =>
    one_mark P a u adv q w k (lt_of_lt_of_le (mem_range.mp h) hm)) ?_
  simp

def history (i : (U).I) := ((U).out i).1 ++ ((U).out i).2.1
theorem density_mean [Fintype Msg] :
    (U).law.ev (fun i => density P a (history P a u adv q w i)) = mean a (2^40+w.cap) := by
  have e := blindTapeLaw (2^26) (pass P a u.t) (dist P a u.t) u.oth adv q (2^40) w.cap
    (density P a) (dens_nn P a)
  have cm := cov_mean P a u (2^40+w.cap)
  rw [ev_congr_S (sampleList_append (dist P a u.t) (2^40) w.cap).symm,
    funext (cov_now P a u)] at cm
  simp only [expectedValue_bind,expectedValue_pure] at cm
  have nn : 0 ≤ (U).law.ev (fun i => density P a (history P a u adv q w i)) :=
    sum_nonneg fun i _ => mul_nonneg ((U).law.pos i) (dens_nn _ _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr nn) (Rat.cast_nonneg.mpr (avg_nn P a u.t _))).mp (e.trans cm))

local notation "C" => tapeCount (2^26) (pass P a u.t) (dist P a u.t) u.oth adv q (2^40) w.cap
def early (i : (U).I) :=
  leave (event P) q w.cap ((U).out i).1 ((U).out i).2.1 ((U).out i).2.2.core.early.length
theorem short [Fintype Msg] (cap : w.cap = 8) (hq : q ≤ 2^48) :
    (U).law.ev (early P a u adv q w) ≤ 16 * mean a (min q (2^40)+8)+1/2^344 := by
  let flag := marked P a u adv q w
  refine (RootGame.mono _ (g:=fun i => 2 * PrefixMean.marks flag 8 i + (((C).n i).choose 8:ℚ)) ?_).trans ?_
  · intro i
    unfold early leave
    split
    next e =>
      have t : 8 < (C).n i := lt_of_le_of_lt cap.ge e
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (PrefixMean.markPos flag 8 i))
        (by exact_mod_cast Nat.choose_pos t.le)
    next e =>
      have t : (C).n i ≤ w.cap := le_of_not_gt e
      exact le_add_of_le_of_nonneg (PrefixMean.markPaid C flag 8 i (t.trans_eq cap)) (Nat.cast_nonneg _)
  rw [RootGame.add,RootGame.mul]
  refine add_le_add ?_ (PrefixMean.eight C hq)
  have m := all_marks P a u adv q w 8 cap.ge
  have e := congrArg (fun x => (8:ℚ) * mean a (min q (2^40) + x)) cap
  rw [show (16:ℚ) = 2*8 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (m.trans_eq e) (by norm_num)
#print axioms short
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
