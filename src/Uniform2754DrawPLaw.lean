import Alias29ExternalTrial
import Uniform2754DrawPExactDraw
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
variable (P : Point) (m : Mask (Fin 512)) (t : Carry P)

def conditionalDraw (P : Point) (m : Mask (Fin 512)) (t : Carry P) (f : Place → Ticket → ℚ) :=
  umean Answer (oneDraw P m t f) / odds P m
def read (P : Point) (x : Answer) : Place × Ticket :=
  if h : good P (limbs x) then
    let s := layout P ⟨x,h⟩
    (s.1,s.2.2.1,s.2.2.2.1)
  else default
def check (P : Point) (m : Mask (Fin 512)) (t : Carry P) (x : Answer) : Bool :=
  if h : good P (limbs x) then
    let s := layout P ⟨x,h⟩
    let c := s.2
    decide (s.1 ∈ m.allowed ∧ c.2.2.2.1 = t s.1 c.1 c.2.1 c.2.2.1 c.2.2.2.2)
  else false

theorem draw (f : Place → Ticket → ℚ) :
    (fun x => if check P m t x then f (read P x).1 (read P x).2 else 0) = oneDraw P m t f := by
  funext x
  by_cases h : good P (limbs x)
  · simp only [check,read,oneDraw,prize,dif_pos h,decide_eq_true_eq]
    split_ifs <;> tauto
  · simp [check,oneDraw,h]

theorem unit : umean Answer (fun x => if check P m t x then 1 else 0) = odds P m := by
  rw [draw P m t (fun _ _ => 1),exactDraw]
  simp only [umean_const,RootGame.const,mul_one]
theorem pos : 0 < odds P m := by
  have hm := m.positive
  have hh : (0:ℚ) < (copies P:ℚ) := Nat.cast_pos.mpr (Nat.mul_pos P.hpos (by norm_num))
  have ht : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  exact div_pos (mul_pos (mul_pos hm hh) ht) (by positivity)
def live := univ.filter (fun x => check P m t x = true)
theorem exists_live : Nonempty (live P m t) := by
  by_contra h
  have z (d : Answer) : ¬check P m t d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := pos P m
  rw [←unit P m t] at u
  simp [z,umean] at u

def pass := check P m t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
  letI := exists_live P m t
  Subtype.val <$> Counter92.uniform (live P m t)

theorem law_draw (f : Place → Ticket → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (dist P m t) (fun d => ENNReal.ofReal (f (read P d).1 (read P d).2 : ℝ)) =
      ENNReal.ofReal (conditionalDraw P m t f : ℝ) := by
  let := exists_live P m t
  rw [dist,expectedValue_map,uniformMean
    (fun x : live P m t => f (read P x.val).1 (read P x.val).2) (fun _ => hf _ _)]
  rw [live,filterMean (fun d => check P m t d = true) (fun d => f (read P d).1 (read P d).2),
    draw,unit,conditionalDraw]
theorem pass_prob : chance (pass P m t) (· = true) = odds P m := by
  obtain ⟨l,_,e⟩ := chance_ok (pass P m t) (· = true)
  apply Rat.cast_injective (α:=ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr l) (Rat.cast_nonneg.mpr (pos P m).le)).mp
  rw [e,pass,expectedValue_map,←unit P m t,←uniformMean _ (fun _ => by split <;> norm_num)]
  apply congrArg (expectedValue _)
  funext x
  cases e : check P m t x <;> simp [ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind]
#print axioms law_draw
#print axioms pass_prob
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
