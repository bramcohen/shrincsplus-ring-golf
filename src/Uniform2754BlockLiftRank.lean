import Uniform2754BlockLiftComputed

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Polynomial

theorem prefix_depart (q p : Pattern) (t v : Word) (i : ℕ)
    (quiet : ∀ s ∈ q, s.1 = false) :
    depart i (q++p) t v = (2^(q++p).length - 2^p.length) + depart (i+q.length) p t v := by
  induction q generalizing i with
  | nil => simp
  | cons s q ih =>
    have ne := quiet s (List.mem_cons_self ..)
    rw [List.cons_append,depart]
    simp only [ne,Bool.false_and,Bool.false_eq_true,if_false,List.length_cons,
      ih (i+1) (fun z hz => quiet z (List.mem_cons_of_mem _ hz)),pow_succ]
    rw [show i+1+q.length=i+(q.length+1) by omega]
    have le : 2^p.length ≤ (2:ℕ)^(q++p).length :=
      Nat.pow_le_pow_right (by decide) (by simp)
    omega

def outside (q p : Pattern) := (2^(q++p).length - 2^p.length) * 2025
theorem prefix_mass (q p : Pattern) (t : Word) (quiet : ∀ s ∈ q, s.1 = false) :
    a (q++p) t = outside q p + exits q.length p t := by
  unfold a exits outside
  rw [←rankTotals.2]
  generalize words = ws
  induction ws with
  | nil => simp
  | cons z ws ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,prefix_depart _ _ _ _ _ quiet,Nat.zero_add]
    ring

theorem outside_exact (q p : Pattern) (len : (q++p).length = 4) :
    outside q p = (16 - (16 >>> q.length)) * 2025 := by
  unfold outside
  rw [len]
  have e : p.length = 4 - q.length := by rw [List.length_append] at len;omega
  have le : q.length ≤ 4 := by rw [List.length_append] at len;omega
  rw [e]
  generalize q.length = r at *
  interval_cases r <;> decide
#print axioms prefix_mass
#print axioms outside_exact

end
end Alias29.U2754.BlockLift

