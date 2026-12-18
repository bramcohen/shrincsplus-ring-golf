import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Windows RateAudit Counter92 Finset
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {I : Type} [Fintype I] (μ : Law I)

def avg (r : I → ℝ≥0∞) := ∑ i, r i * ENNReal.ofReal (μ.wt i : ℝ)

theorem avg_mono {a b : I → ℝ≥0∞} (h : ∀ i, a i ≤ b i) : avg μ a ≤ avg μ b :=
  sum_le_sum fun i _ => mul_le_mul' (h i) le_rfl

theorem avg_add (a b : I → ℝ≥0∞) :
    avg μ (fun i => a i + b i) = avg μ a + avg μ b := by
  simp only [avg,add_mul,sum_add_distrib]

theorem avg_const (c : ℝ≥0∞) : avg μ (fun _ => c) = c := by
  rw [avg,←mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (μ.pos i)),
    ←Rat.cast_sum,show (∑ i, μ.wt i) = 1 from μ.3,Rat.cast_one,ENNReal.ofReal_one,mul_one]

theorem avg_ev {A : Type} (p : ProbComp A) (f : I → A → ℝ≥0∞) :
    avg μ (fun i => expectedValue p (f i)) = expectedValue p (fun a => avg μ (fun i => f i a)) := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  unfold avg
  generalize (univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simp [ev_const]
  | @insert b t h ih =>
    simp only [sum_insert h,expectedValue_add,expectedValue_mul_const,ih]

variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
    (g : Game D) (d : ProbComp (Option D)) (A : Adv Salt Msg D) (q L : Nat) (w : Row)

structure Reward (Msg D : Type) where
  hit : Disc Msg D → Prop
  fee : Disc Msg D → ℝ≥0∞

variable (R : Reward Msg D)
def readout (c : Disc Msg D) : ℝ≥0∞ :=
  let z := {c with otherBad := false}
  (if signal g c ∨ R.hit z then 1 else 0) + R.fee z

def active (b e : List D) (s : St Salt Msg D) : ℝ≥0∞ :=
  let z := {s.core with otherBad := false}
  (if seenMain g.covered (b++e) s ∨ R.hit z then 1 else 0) + R.fee z

def tables := expectedValue (tab (fun (_ : Msg) => (config g).r0Dist)) fun r =>
  expectedValue (tab (fun _ => d)) fun T => readout g R (erun (config g) r T A q L emptyCore).1

theorem visible (eq : 𝒮[accDist (config g)] = 𝒮[d]) :
    tables g d A q L R =
    expectedValue (sampleList g.dist L) fun b =>
      expectedValue (sampleList g.dist w.cap) fun e =>
        expectedValue (run (config g) A q L (initSt b e)) (fun t => readout g R t.core) :=
  visibleEV (config g) d eq A q L w.cap (readout g R) (fun _ _ => rfl)

omit [Fintype Msg] [Inhabited D] in
theorem output_point (b e : List D) (hb : b.length = L) (he : e.length = w.cap)
    (t : St Salt Msg D) (ht : t ∈ support (run (config g) A q L (initSt b e))) :
    readout g R t.core ≤ active g R b e t +
      ENNReal.ofReal (leave g.covered q w.cap b e t.core.early.length:ℝ) := by
  have z := Counter92.point (config g) g.covered g.mono q L w.cap A b e hb he t ht
  unfold readout active
  dsimp only
  rw [add_right_comm _ (R.fee _) (ENNReal.ofReal _)]
  apply add_le_add_left
  by_cases hit : R.hit {t.core with otherBad := false}
  · simp only [hit,or_true,if_true]
    exact le_self_add
  simp only [hit,or_false]
  split
  · rename_i sig
    rw [ind_of (show detBad g.covered t.core from Or.inr sig)] at z
    refine z.trans (add_le_add ?_ le_rfl)
    split
    next i => exact (ind_of i).le
    next i => exact (ind_of_not i).le
  exact bot_le

#print axioms output_point
end
end Short2755.Primary.RootGame.Alias29.External.Stopped.Reader

