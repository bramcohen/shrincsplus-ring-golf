import Alias29Physical
import RootMainBad
import RootEarlyShared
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

theorem split_at {x : ℚ} (q : ℕ) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    1-(1-x)^q ≤ floorQ*q+(1-(1-(x-floorQ))^q) := by
  have p : 0 ≤ floorQ := by decide +kernel
  have t := RateAudit.tangent x (x-floorQ) (p.trans lo) hi (by linarith) (by linarith) q
  have h : (1-(x-floorQ))^(q-1) ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ 1-(x-floorQ)) (by linarith)
  linear_combination t + (q:ℚ)*floorQ*h

variable (adv : Adv Salt Msg D) (q L : ℕ) (w : Row)
def sample := tapeSample (2^26) g.acc g.dist g.oth adv q L w.cap
def xrate (i : (sample g adv q L w).I) :=
  let t := (sample g adv q L w).out i
  price g (t.1++t.2.1)
def flag (b e : List D) (n : ℕ) : ℚ :=
  if ∃ k < n, Xk g.covered (b.take q) e k then (1:ℚ)/n else 0
def debit (b e : List D) (n : ℕ) :=
  1-(1-price g (b++e))^q + leave g.covered q w.cap b e n
def onTape (i : (sample g adv q L w).I) :=
  let t := (sample g adv q L w).out i
  debit g q w t.1 t.2.1 t.2.2.core.early.length

theorem pay :
    Pr[detBad g.covered | detGame (config g) adv q L] ≤
      ENNReal.ofReal ((sample g adv q L w).law.ev (onTape g adv q L w):ℝ) := by
  have eq := (sample g adv q L w).lift (fun t => debit g q w t.1 t.2.1 t.2.2.core.early.length)
    (fun t => by
      obtain ⟨lo,hi,_⟩ := rates g (t.1++t.2.1)
      have p : 0 ≤ floorQ := by decide +kernel
      exact add_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
        (leaveNN _ _ _ _ _ _))
  refine le_trans ?_ eq.ge
  rw [probEvent_eq_ev_ind,ev_congr_S (detGame_eq_blind (config g) adv q L w.cap)]
  simp only [blind,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono_of_support
  intro b hb
  apply expectedValue_mono_of_support
  intro e he
  obtain ⟨lo,hi,t⟩ := rates g (b++e)
  exact perTape (config g) g.covered g.mono q L w.cap adv b e
    (sampleList_length_of_mem _ _ _ hb) (sampleList_length_of_mem _ _ _ he)
    _ ((by decide +kernel : 0 ≤ floorQ).trans lo) hi
    (g.other.trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (le_max_left _ _)))) t
#print axioms pay
end
end Short2755.Primary.RootGame.Alias29.External
