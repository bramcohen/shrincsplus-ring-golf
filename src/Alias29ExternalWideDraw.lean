import Alias29ExternalWide
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest ShrincsGolfCandidate.CodeW
variable (a : SetData) (t : Carry)
def good (x : Answer) := check Search.bare t x && decide ((read x).1 ∈ a.s)
def freq := odds Search.bare * ((size a.s:ℚ)/(29*(Z:ℚ)))
theorem freq_pos : 0 < freq a := mul_pos (pos _) (div_pos (sizePos a) (by decide +kernel))
theorem freq_hi : freq a ≤ Alt131.acc := by
  unfold freq
  have e := div_le_one_of_le₀ (limits a).2 (by decide +kernel)
  exact (mul_le_of_le_one_right (pos _).le e).trans_eq Search.fullPrice

def visit (f : Place → Ticket → ℚ) := (law a).ev fun j => umean Ticket (f j)
theorem draw (f : Place → Ticket → ℚ) :
    umean Answer (fun x => if good a t x then f (read x).1 (read x).2 else 0) =
      freq a * visit a f := by
  let g := fun (j : Place) (x : Ticket) => if j ∈ a.s then f j x else (0:ℚ)
  have e : (fun x => if good a t x then f (read x).1 (read x).2 else 0) =
      oneDraw Search.bare t g := by
    rw [←External.draw]
    funext x
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,g,ite_and]
  rw [e,exactDraw,freq,mul_assoc,visit]
  apply congrArg (odds Search.bare * ·)
  rw [Law.ev,Law.ev,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [rate0]
  change _ = _ * (((if j ∈ a.s then _root_.Alias29.rawMass j else 0:ℕ):ℚ) / size a.s * _)
  by_cases h : j ∈ a.s
  · simp only [g,if_pos h]
    have ne := (sizePos a).ne'
    field_simp
  · simp only [g,if_neg h,umean_const,Nat.cast_zero,zero_div,mul_zero,zero_mul]
theorem freq_eq :
    umean Answer (fun x => if good a t x then 1 else 0) = freq a := by
  rw [draw a t (fun _ _ => 1),visit]
  simp only [umean_const,RootGame.const,mul_one]
def live := univ.filter (fun x => good a t x = true)
theorem exists_live : Nonempty (live a t) := by
  by_contra h
  have z (d : Answer) : ¬good a t d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := freq_pos a
  rw [←freq_eq a t] at u
  simp [z,umean] at u

def pass := good a t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
  letI := exists_live a t
  Subtype.val <$> Counter92.uniform (live a t)

theorem law_draw (f : Place → Ticket → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (dist a t) (fun d => ENNReal.ofReal (f (read d).1 (read d).2 : ℝ)) =
      ENNReal.ofReal (visit a f : ℝ) := by
  let := exists_live a t
  rw [dist,expectedValue_map,uniformMean
    (fun x : live a t => f (read x.val).1 (read x.val).2) (fun _ => hf _ _)]
  rw [live,filterMean (fun d => good a t d = true) (fun d => f (read d).1 (read d).2),
    draw,freq_eq,mul_div_cancel_left₀ _ (freq_pos a).ne']
theorem pass_prob : chance (pass a t) (· = true) = freq a := by
  obtain ⟨l,_,e⟩ := chance_ok (pass a t) (· = true)
  apply Rat.cast_injective (α:=ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr l) (Rat.cast_nonneg.mpr (freq_pos a).le)).mp
  rw [e,pass,expectedValue_map,←freq_eq a t,←uniformMean _ (fun _ => by split <;> norm_num)]
  apply congrArg (expectedValue _)
  funext x
  cases e : good a t x <;> simp [ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind]
#print axioms law_draw
#print axioms pass_prob
end
end Short2755.Primary.RootGame.Alias29.External.Wide


-- rss41004
