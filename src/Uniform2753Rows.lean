import Uniform2753Gate
import Alias29ColumnJointKeys
namespace Uniform2753.Bridge
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.CodeW
open Alias29.Shortage Alias29.Shortage.Keys Alt131 Alias29.SearchCost
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
variable {i : ℕ}

structure Search (i : ℕ) (Ω ι : Type) [Fintype Ω] where
  r : Ranks i
  unavailable : Ω → Prop
  list : Ω → List ι
  shortage : pr unavailable ≤ (loss i : ℝ)
  distinct : ∀ o, ¬ unavailable o → (list o).Nodup
  length : ∀ o, ¬ unavailable o → (list o).length = offers i

def Search.failed (s : Search i Ω ι) (p : Ω × (ι → Ans)) : Prop :=
  s.unavailable p.1 ∨ lost (good s.r) (raw s.r) p.2 (s.list p.1) 14

theorem Search.bound (s : Search i Ω ι) (hi : i < 4) :
    pr s.failed ≤ (pL i : ℝ) := by
  let E := fun p : Ω × (ι → Ans) => s.unavailable p.1
  let F := fun p : Ω × (ι → Ans) => ¬ E p ∧ s.failed p
  have hE : pr E ≤ (loss i : ℝ) := by
    unfold E
    rw [pr_fst]
    exact s.shortage
  have hF : pr F ≤ (pL i : ℝ) - loss i := by
    refine pr_prod_le _ _ fun o => ?_
    by_cases bad : s.unavailable o
    · have le : ∀ j < 4, loss j ≤ pL j := by decide +kernel
      have hn := sub_nonneg.mpr ((Rat.cast_le (K:=ℝ)).mpr (le i hi))
      simpa [F,E,bad,pr] using hn
    · have h := scan s.r hi _ (s.distinct o bad) (s.length o bad)
      refine le_trans ?_ (le_sub_iff_add_le'.mpr h)
      unfold pr
      refine ex_le_ex fun f => ?_
      simp [F,E,Search.failed,bad,failT]
  have h : pr s.failed ≤ pr (fun x => E x ∨ F x) :=
    pr_mono (by unfold F; intro x; tauto)
  exact (h.trans ((pr_or _ _).trans (add_le_add hE hF))).trans (by linarith)

variable {D : Finset Query} {A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
structure Row (bad : (D → Ans) → Finset A) (i : ℕ) (a : A) (J Ω ι : Type) [Fintype Ω] where
  p : Placement D J
  parse : (J → Ans) ≃ Ω × (ι → Ans)
  search : (D → Ans) → Search i Ω ι
  keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
  fail : ∀ x v, a ∈ bad (p.install x v) → (search x).failed (parse v)

variable {bad : (D → Ans) → Finset A} {a : A}
def Row.test (r : Row bad i a J Ω ι) (hi : i < 4) :
    Test bad (2^B i-1) a where
  J := J
  p := r.p
  other := r.keep
  one x := by
    have ht : umean (J → Ans) (fun v => if a ∈ bad (r.p.install x v) then 1 else 0) ≤ pL i := by
      apply (Rat.cast_le (K:=ℝ)).mp
      apply le_trans (b:=pr (fun v => a ∈ bad (r.p.install x v)))
      · rw [←bridgePr]
        apply le_of_eq
        congr 2
        funext v
        split_ifs <;> rfl
      exact (pr_mono (r.fail x)).trans ((pr_equiv r.parse (r.search x).failed).le.trans
        ((r.search x).bound hi))
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (checks i hi).2.2.2.2.2

theorem together (hi : i < 4) (rows : ∀ a, Row bad i a J Ω ι) (s : Finset A) :
    umean (D → Ans) (flag bad s) * ((2^B i-1 : ℕ):ℚ)^s.card ≤ 1 :=
  simultaneous (fun a => (rows a).test hi) s
theorem allSets (f : Seed D → Finset A) (hi : i < 4)
    (rows : ∀ sk a, Row (fun t => f (sk,t)) i a J Ω ι) (k : ℕ) :
    Joint (original D) f (2^B i-1) k := by
  have hd : ∀ l < 4, 0 < (2^B l-1 : ℕ) := by decide +kernel
  exact joint f (hd i hi) (fun sk a => (rows sk a).test hi) k
#print axioms allSets
#print axioms together
end
end Uniform2753.Bridge
