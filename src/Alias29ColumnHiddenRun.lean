import Alias29ColumnVisible
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
section
open scoped ENNReal Classical
variable {A B : Type} (p : ProbComp (A × B)) (f : A → B → ℝ≥0∞)
def mass (x : A) := ∑' y : B, Pr[= (x,y) | p]
def weighted (x : A) := ∑' y : B, Pr[= (x,y) | p] * f x y
def compress (x : A) := weighted p f x / mass p x
theorem mass_bound (x : A) : mass p x ≤ 1 := by
  have e : (∑' a, mass p a) = 1 := by
    have t : expectedValue p (fun _ => (1:ℝ≥0∞)) = 1 := expectedValue_const (by simp) _
    simpa only [expectedValue_def,mul_one,ENNReal.tsum_prod',mass] using t
  exact (ENNReal.le_tsum (f:=mass p) x).trans e.le

variable (small : ∀ x y, f x y ≤ 1)
include small in
theorem weighted_le (x : A) : weighted p f x ≤ mass p x := by
  apply ENNReal.tsum_le_tsum
  intro y
  exact mul_le_of_le_one_right (by simp) (small x y)
include small in
theorem compress_le (x : A) : compress p f x ≤ 1 :=
  (ENNReal.div_le_div_right (weighted_le p f small x) _).trans ENNReal.div_self_le_one

include small in
theorem compress_ev (win : A → Prop) :
    expectedValue p (fun z => if win z.1 then 1 else f z.1 z.2) =
    expectedValue p (fun z => if win z.1 then 1 else compress p f z.1) := by
  simp only [expectedValue_def,ENNReal.tsum_prod']
  apply tsum_congr
  intro x
  by_cases e : win x
  · simp only [e,if_true]
  simp only [e,if_false,ENNReal.tsum_mul_right]
  change weighted p f x = mass p x * (weighted p f x / mass p x)
  exact (ENNReal.mul_div_cancel' (fun eq => le_antisymm ((weighted_le p f small x).trans eq.le) bot_le)
    (fun eq => absurd eq (ne_of_lt ((mass_bound p x).trans_lt ENNReal.one_lt_top)))).symm
#print axioms compress_ev
end

open Short2755.Primary.RootGame.Alias29.External.Projection
open scoped ENNReal
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] [Finite G] [Finite Msg]
    [Inhabited D] [Inhabited G]
variable (P : Prm G D) (d : ProbComp (Option D))
theorem countedEV (e : 𝒮[accDist P] = 𝒮[d]) (A : Adv G Msg D) (q L N : ℕ)
    (F : Core G Msg D × ℕ → ℝ≥0∞) (hF : ∀ c b n, F ({ c with otherBad := b },n) = F (c,n)) :
    (expectedValue (tab (fun (_ : Msg) => P.r0Dist)) fun r =>
      expectedValue (tab (fun _ => d)) fun T => F (erun P r T A q L emptyCore)) =
    (expectedValue (sampleList P.dist L) fun b =>
      expectedValue (sampleList P.dist N) fun a =>
        expectedValue (runO P A q L (initSt b a)) (fun x => F (x.1.core,x.2))) := by
  have h := gameEV P d e A q L F hF
  have v := ev_congr_S (detGameO_eq_blind P A q L N) F
  simp only [detGameO,expectedValue_bind,expectedValue_pure] at v
  exact h.symm.trans v

open scoped Classical in
theorem count_reduce (A : Adv G Msg D) (q L : ℕ) (u : St G Msg D)
    (f : St G Msg D → ℕ → ℝ≥0∞) (small : ∀ x y, f x y ≤ 1)
    (win : St G Msg D → Prop) :
    expectedValue (runO P A q L u) (fun x => if win x.1 then 1 else f x.1 x.2) =
    expectedValue (run P A q L u) (fun x => if win x then 1 else compress (runO P A q L u) f x) := by
  rw [compress_ev _ _ small,←runO_fst]
  simp only [expectedValue_bind,expectedValue_pure]
#print axioms count_reduce
#print axioms countedEV
end
end Alias29.TableRun
