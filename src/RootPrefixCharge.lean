import RootPrefixCov
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {D Msg : Type} [DecidableEq Msg] (a : Bad)
    (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q L N : ℕ) (read : D → P × Choice)
local notation "R" => tapeSample T acc dist oth adv q L N
local notation "P₀" => params T acc dist oth

def omittedFlag (k : ℕ) (b e : List D) : ℚ :=
  if Xk (physical read) (b.take q) e k then 1 else 0

theorem markMean (hd : Gives (draw a) dist read) {k : ℕ} (hk : k < N) :
    (R).law.ev (fun i => omittedFlag q read k ((R).out i).1 ((R).out i).2.1) ≤
      PrefixMean.average a (min q L+N) := by
  have eq := (R).lift (fun t => omittedFlag q read k t.1 t.2.1)
    (fun _ => by unfold omittedFlag; split <;> norm_num)
  have flag (b e : List D) :
      ENNReal.ofReal (omittedFlag q read k b e : ℝ) = ind (Xk (physical read) (b.take q) e k) := by
    unfold omittedFlag
    split
    next h => rw [ind_of h]; norm_num
    next h => rw [ind_of_not h]; norm_num
  simp only [blind,expectedValue_bind,expectedValue_pure,flag,ev_const] at eq
  have le := prefixOmitted P₀ (physical read) (physicalMono read) q L N k hk
  rw [covMean P₀ a read hd] at le
  have pos : 0 ≤ PrefixMean.average a (min q L+N) := by
    unfold PrefixMean.average
    apply sum_nonneg
    intro j _
    have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
    have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
    by_cases h : j ∈ live a
    · have e : (draw a).wt j = Distinct.rate (weight a) (cls j) := if_pos h
      dsimp only
      rw [e]
      have safe := (control hl hu (cls j)).1
      exact mul_nonneg safe.lo (PrefixMean.zeroLess safe.lo (safe.hi.trans (by norm_num)) _ _)
    · have e : (draw a).wt j = 0 := if_neg h
      rw [e,zero_mul]
  exact (Rat.cast_le (K:=ℝ)).mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr pos)).mp
    (eq.le.trans le))

def marked (m : ℕ) (i : (R).I) :=
  ∑ k ∈ range m, omittedFlag q read k ((R).out i).1 ((R).out i).2.1

theorem markedMean (hd : Gives (draw a) dist read) {m : ℕ} (hm : m ≤ N) :
    (R).law.ev (marked T acc dist oth adv q L N read m) ≤
      m * PrefixMean.average a (min q L+N) := by
  unfold marked Law.ev
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k h => markMean a T acc dist oth adv q L N read hd
    (lt_of_lt_of_le (mem_range.mp h) hm)) ?_
  simp
#print axioms markedMean
end
end Short2755.Primary.RootGame.Counter92
