import Alias29ExternalTrial
import Uniform2754DrawExactDraw
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
variable (m : Mask (Fin 512)) (t : Carry)

def conditionalDraw (m : Mask (Fin 512)) (t : Carry) (f : Place → Ticket → ℚ) :=
  umean Answer (oneDraw m t f) / odds m
def read (x : Answer) : Place × Ticket :=
  if h : good (limbs x) then
    let s := layout ⟨x,h⟩
    (s.1,s.2.2.1,s.2.2.2.1)
  else default
def check (x : Answer) : Bool :=
  if h : good (limbs x) then
    let s := layout ⟨x,h⟩
    let c := s.2
    decide (s.1 ∈ m.allowed ∧ c.2.2.2.1 = t s.1 c.1 c.2.1 c.2.2.1 c.2.2.2.2)
  else false

theorem draw (f : Place → Ticket → ℚ) :
    (fun x => if check m t x then f (read x).1 (read x).2 else 0) = oneDraw m t f := by
  funext x
  by_cases h : good (limbs x)
  · simp only [check,read,oneDraw,prize,dif_pos h,decide_eq_true_eq]
    split_ifs <;> tauto
  · simp [check,oneDraw,h]

theorem unit : umean Answer (fun x => if check m t x then 1 else 0) = odds m := by
  rw [draw m t (fun _ _ => 1),exactDraw]
  simp only [umean_const,RootGame.const,mul_one]
theorem pos : 0 < odds m := by
  have := m.positive
  unfold odds copies
  positivity
def live := univ.filter (fun x => check m t x = true)
theorem exists_live : Nonempty (live m t) := by
  by_contra h
  have z (d : Answer) : ¬check m t d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := pos m
  rw [←unit m t] at u
  simp [z,umean] at u

def pass := check m t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
  letI := exists_live m t
  Subtype.val <$> Counter92.uniform (live m t)

theorem law_draw (f : Place → Ticket → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (dist m t) (fun d => ENNReal.ofReal (f (read d).1 (read d).2 : ℝ)) =
      ENNReal.ofReal (conditionalDraw m t f : ℝ) := by
  let := exists_live m t
  rw [dist,expectedValue_map,uniformMean
    (fun x : live m t => f (read x.val).1 (read x.val).2) (fun _ => hf _ _)]
  rw [live,filterMean (fun d => check m t d = true) (fun d => f (read d).1 (read d).2),
    draw,unit,conditionalDraw]
theorem pass_prob : chance (pass m t) (· = true) = odds m := by
  obtain ⟨l,_,e⟩ := chance_ok (pass m t) (· = true)
  apply Rat.cast_injective (α:=ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr l) (Rat.cast_nonneg.mpr (pos m).le)).mp
  rw [e,pass,expectedValue_map,←unit m t,←uniformMean _ (fun _ => by split <;> norm_num)]
  apply congrArg (expectedValue _)
  funext x
  cases e : check m t x <;> simp [ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind]
#print axioms law_draw
#print axioms pass_prob
end
end Short2755.Primary.RootGame.Alias29.Draw2754
