import Alias29HighReplay
import RootMainBad
import RootEarlyBatch
import RootEarlyDraw
import TerminalBridge
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
def chance {A : Type} (p : ProbComp A) (e : A → Prop) : ℚ :=
 let r := Classical.choice (represented p)
 r.law.ev (fun i => if e (r.out i) then 1 else 0)
theorem chance_ok {A : Type} (p : ProbComp A) (e : A → Prop) :
  0 ≤ chance p e ∧ chance p e ≤ 1 ∧
  ENNReal.ofReal (chance p e : ℝ) = expectedValue p (fun x => ind (e x)) := by
 let r := Classical.choice (represented p)
 constructor
 · exact sum_nonneg fun i _ => mul_nonneg (r.law.pos i) (by dsimp only;split <;> norm_num)
 constructor
 · exact (RootGame.mono r.law (g:=fun _ => 1) (fun _ => by split <;> norm_num)).trans
    (RootGame.const r.law 1).le
 · refine (r.lift (fun x => if e x then 1 else 0) (fun _ => by split <;> norm_num)).trans ?_
   apply congrArg (expectedValue p)
   funext x
   by_cases h : e x
   · simp [ind,h]
   · simp [ind,h]
structure Game (D : Type) where
 acc : ProbComp Bool
 dist : ProbComp D
 oth : ProbComp Bool
 covered : List D → D → Prop
 mono : ∀ (a b : List D) (g : D), (∀ y ∈ a, y ∈ b) → covered a g → covered b g
 other : expectedValue oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (Alt131.c:ℝ)
variable {D Msg : Type} [DecidableEq Msg] (g : Game D)
def config := params (2^26) g.acc g.dist g.oth
def price (b : List D) := max Alt131.c (chance g.acc (· = true)*chance g.dist (g.covered b))
theorem rates (b : List D) :
  floorQ ≤ price g b ∧ price g b ≤ 1 ∧ Ycov (config g) g.covered b ≤ ENNReal.ofReal (price g b:ℝ) := by
 obtain ⟨l,h,e⟩ := chance_ok g.acc (· = true)
 obtain ⟨l',h',e'⟩ := chance_ok g.dist (g.covered b)
 refine ⟨(by decide +kernel : floorQ ≤ Alt131.c).trans (le_max_left _ _),
  max_le (by decide +kernel) ((mul_le_mul h h' l' zero_le_one).trans (by norm_num)),?_⟩
 refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr
  (le_max_right Alt131.c (chance g.acc (· = true)*chance g.dist (g.covered b)))))
 rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr l),e,e',mul_comm,←ev_const_mul]
 unfold Ycov config params
 apply expectedValue_mono
 intro x
 cases x <;> simp [ind]
variable (adv : Adv Salt Msg D) (q L : ℕ) (w : Row)
def sample := tapeSample (2^26) g.acc g.dist g.oth adv q L w.cap
def xrate (i : (sample g adv q L w).I) :=
 let t := (sample g adv q L w).out i
 price g (t.1++t.2.1)
def flag (b e : List D) (n : ℕ) : ℚ :=
 if ∃ k < n, Xk g.covered (b.take q) e k then (1:ℚ)/n else 0
end
end Short2755.Primary.RootGame.Alias29.External
