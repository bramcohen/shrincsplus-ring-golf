import Uniform2754FinalPMean
import Uniform2752FinalPInterval
/-! Statement and proofs; built by the lead before landing.

Scan-point-parametric mark bounds for checklist 2.4.1: `scale_le` (the historical scale `Measure.scale` is at most the
live scale `scaled P`), `raw_of_live`, `one_mark`, `all_marks`, `seen_mean` and `early_bound` (the early bound under the
live hypothesis `<= 1/2/scaled P`). The scan point `P` and the upper end `H` are parameters: every scan-dependent theorem
takes `InScanH H P`, i.e. `Klo <= P.K <= H`, from `Uniform2752FinalPInterval`. The `K = 5713` instance is a corollary in
this file (`scale_le_5713`, `raw_of_live_5713`, `early_bound_5713`).

Hypotheses that remain: none beyond `InScanH H P`. The only kernel check, `Measure.scale <= a0 * 2^127`, mentions neither
`P` nor `H` and is proved in this file. Literals that are not functions of `K`: `380688`, `2^40`, `2^48`, `1024`, `8`,
and the reference point behind `a0` (`4379`).

Joint satisfiability: `InScanH 5713 P` is inhabited by any scan point with `4379 <= P.K <= 5713`, so every hypothesis
holds at `H = 5713`. -/

set_option autoImplicit false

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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
namespace Long

/-- The historical scale `Measure.scale = acc * 2^127` (taken at `K = 4002`) is below the live
scale `scaled P` on the scan interval. -/
theorem scale_le {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScanH H P) :
    _root_.Short2755.Primary.Grid.Join.Measure.scale ≤
      _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P := by
  have h := _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.acc_ge P hK
  have h0 : _root_.Short2755.Primary.Grid.Join.Measure.scale ≤
      _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.a0 * 2^127 := by
    decide +kernel
  unfold _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled
  exact h0.trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem raw_of_live {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScanH H P) {x : ℚ}
    (h : x ≤ 1/2/_root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P) :
    x ≤ 1/2/_root_.Short2755.Primary.Grid.Join.Measure.scale := by
  refine h.trans ?_
  have s := scale_le P hK
  have sp := _root_.Short2755.Primary.Grid.Join.Measure.scale_pos
  have lp := _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled_pos P
  rw [div_le_div_iff₀ lp sp]
  linarith

section
variable {Msg : Type} [DecidableEq Msg] {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P)
  (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample u.game adv q (2^40) w
def marked (i : (U).I) (k : ℕ) := Xk (Wide.Scan2754P.event P) (((U).out i).1.take q) ((U).out i).2.1 k

theorem one_mark (k : ℕ) (hk : k < w.cap) :
    (U).law.ev (fun i => if marked u adv q w i k then 1 else 0) ≤ average u.key (min q (2^40)+w.cap) := by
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
    q (2^40) w.cap k hk
  have cm := cov_mean u (min q (2^40)+w.cap)
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (avg_nn u _))).mp
    (eq.le.trans (le.trans cm.le)))

theorem all_marks (m : ℕ) (hm : m ≤ w.cap) :
    (U).law.ev (PrefixMean.marks (marked u adv q w) m) ≤ m * average u.key (min q (2^40)+w.cap) := by
  unfold PrefixMean.marks Law.ev
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k h => one_mark u adv q w k (lt_of_lt_of_le (mem_range.mp h) hm)) ?_
  simp
end

section
variable (P : _root_.Alias29.U2754.DigestP.Point) {Msg : Type} [DecidableEq Msg] (q : ℕ) (w : Row)
    {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Spec P)
    (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Spec.game (keys k))
local notation "I" => Space G policy q (2^40) w
local notation "R" => trial ν G policy q (2^40) w
local notation "C" => counts ν G policy q (2^40) w
def seen (i : I) := marked (keys i.1) (policy i.1) q w i.2
omit [Fintype Msg] in
theorem seen_mean (m : ℕ) (hm : m ≤ w.cap) :
    (law ν G policy q (2^40) w).ev (PrefixMean.marks (seen P q w keys policy) m) ≤
      m * ν.ev (fun k => average (keys k).key (min q (2^40)+w.cap)) := by
  rw [law,jointLaw.ev,←RootGame.mul]
  exact RootGame.mono ν (fun k => all_marks (keys k) (policy k) q w m hm)

/-- The early bound with the live hypothesis `≤ 1/2/scaled P` in place of the historical one
(which is implied on the scan interval, see `raw_of_live`). -/
theorem early_bound {H : ℕ} (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScanH H P)
    (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (live : ν.ev (fun k => average (keys k).key (2^40+w.cap)) ≤
      1/2/_root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P) :
    (R).tape.ev (terminalCost (R).count.n w (R).earlyScore) ≤ q*PrefixMean.fee w := by
  have raw := raw_of_live P hK live
  change (law ν G policy q (2^40) w).ev
    (terminalCost (C).n w (PrefixMean.share C (seen P q w keys policy))) ≤ _
  by_cases big : 2^48 ≤ q
  · have lo : w.lo ≤ q := by
      rcases l with u|rfl
      · exact u
      · exact le_trans (by decide +kernel) big
    have e := seen_mean P q w ν keys policy w.cap le_rfl
    rw [min_eq_right (le_trans (by decide) big)] at e
    exact PrefixMean.markRegular C _ w hw lo big h
      (e.trans (mul_le_mul_of_nonneg_left raw (by positivity)))
  have e : w = tightG := by
    by_contra ne
    exact big (((PrefixMean.numeric w hw).2.2.2 ne).1.trans (l.resolve_right ne))
  subst w
  refine PrefixMean.markShort _ _ low (le_of_not_ge big) ?_
  refine (seen_mean P q tightG ν keys policy 8 (by decide +kernel)).trans ?_
  rw [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have t := RootGame.mono ν (fun k => folded (keys k).key (min q (2^40)+1024) (2^40+1024)
    (by omega) (by decide))
  rw [RootGame.mul,RootGame.mul] at t
  rw [le_div_iff₀ (by positivity),mul_comm]
  push_cast at t
  have hq : (min (q:ℚ) 1099511627776 + 1024) * 16 ≤ ((q:ℚ)+1024)*16 := by
    gcongr; exact min_le_left _ _
  have nn : 0 ≤ ν.ev (fun k => average (keys k).key (2^40+tightG.cap)) :=
    (RootGame.const ν 0).ge.trans (RootGame.mono ν (fun k => avg_nn (keys k) _))
  rw [show (2:ℚ)^40+1024 = 1099511628800 by norm_num]
  exact t.trans (mul_le_mul hq raw nn (by positivity))
end

/-- The `K = 5713` instance of `scale_le`. -/
theorem scale_le_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScan5713 P) :
    _root_.Short2755.Primary.Grid.Join.Measure.scale ≤ _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P :=
  scale_le P hK

/-- The `K = 5713` instance of `raw_of_live`. -/
theorem raw_of_live_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScan5713 P) {x : ℚ}
    (h : x ≤ 1/2/_root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P) :
    x ≤ 1/2/_root_.Short2755.Primary.Grid.Join.Measure.scale :=
  raw_of_live P hK h

section
variable (P : _root_.Alias29.U2754.DigestP.Point) {Msg : Type} [DecidableEq Msg] (q : ℕ) (w : Row)
    {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Spec P)
    (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Spec.game (keys k))
local notation "I" => Space G policy q (2^40) w
local notation "R" => trial ν G policy q (2^40) w
local notation "C" => counts ν G policy q (2^40) w
/-- The `K = 5713` instance of `early_bound`. -/
theorem early_bound_5713 (hK : _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.InScan5713 P)
    (hw : w ∈ tightTable) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (live : ν.ev (fun k => average (keys k).key (2^40+w.cap)) ≤
      1/2/_root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P) :
    (R).tape.ev (terminalCost (R).count.n w (R).earlyScore) ≤ q*PrefixMean.fee w :=
  early_bound P q w ν keys policy hK hw low l h live
end
#print axioms scale_le
#print axioms raw_of_live
#print axioms early_bound
#print axioms scale_le_5713
#print axioms early_bound_5713
end Long
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
