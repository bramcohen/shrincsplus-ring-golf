import Uniform2754TransportBottomDriverOuterDecoder
import Uniform2754TransportBottomDriverOuterTier
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
section
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer
namespace Physical

variable {K E : Type} [Fintype E] (ξ : K → Law E) (f : K → Failures) (p : K → E → Basis)
def basisAt (k : K) (e : E) := (p k e).scene (f k)
variable (Q : ℕ) (a : ∀ k y, PhysicalData (basisAt f p k) Q y)
def v (k : K) (i : Coin E Q) := (p k i.1.1).value
def distribution (k : K) := draws (ξ k) (basisAt f p k)
def tables (k : K) := tablesOf (basisAt f p k) Q (a k)
def residual (k : K) := residualMean (ξ k) (basisAt f p k) Q (a k)

theorem compare (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (tableCost Q (distribution ξ f p) (tables f p Q a) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (f k) → residual ξ f p Q a k ≤ side k)
    (rare : ∀ k, ¬strong (f k) → ∀ h : usable (f k),
      residual ξ f p Q a k ≤ side k + (coins (ξ k) Q).ev
        (fun i => 1 - (Wide.Scan2754.tries h (v p Q k i).t)^(n k i)))
    (other : ∀ k, ¬usable (f k) → amount k ≤ 1) :
    Comparison f (fun k => coins (ξ k) Q) (v p Q) (fun k => publicDriver (basisAt f p k) Q)
      n Q amount gap := by
  apply comparison_of_index _ _ _ _ _ _ _ _ (distribution ξ f p) (tables f p Q a) raw side decomp debit _ _ other
  · intro L hl w k h
    have eq : (fun i => (postedMasked (v p Q k i) (f k) h).game) =
        (fun i => (basisAt f p k i.1.1).game) := funext fun i => ((p k i.1.1).main_game (f k) h).symm
    rw [eq]
    exact groupsOf _ _ _ _ hl w _ (main k h)
  · intro w k ns h
    have eq : (fun i => Wide.Scan2754.game (Wide.data h) (v p Q k i)) =
        (fun i => (basisAt f p k i.1.1).game) := funext fun i => ((p k i.1.1).rare_game (f k) ns h).symm
    rw [eq]
    exact groupsOf _ _ _ _ (.inl rfl) w _ (rare k ns h)
#print axioms compare

end Physical
end

open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
def exchange (i : I) (x : (I → A) × A) := (Function.update x.1 i x.2,x.1 i)
theorem back (i : I) : Function.Involutive (exchange (A:=A) i) := by
  rintro ⟨a,b⟩
  simp [exchange]
theorem refresh (i : I) (f : (I → A) → ℚ) :
    umean (I → A) f = umean (I → A) fun g => umean A fun a => f (Function.update g i a) := by
  let e : Equiv.Perm ((I → A) × A) := ⟨exchange i,exchange i,back i,back i⟩
  rw [←umean_prod_fst (B:=A) f,←umean_equiv e (fun x => f x.1),umean_prod]
  rfl
theorem swap {I A : Type} [Fintype I] [Fintype A] (f : I → A → ℚ) :
    (umean I fun i => umean A (f i)) = umean A fun a => umean I (fun i => f i a) := by
  have h := umean_equiv (Equiv.prodComm I A) (fun z => f z.2 z.1)
  rw [umean_prod,umean_prod] at h
  exact h
theorem replace (i : I) (f : A → (I → A) → ℚ)
    (stable : ∀ a g x, f a (Function.update g i x) = f a g) :
    (umean (I → A) fun g => f (g i) g) = umean A fun a => umean (I → A) (f a) := by
  rw [refresh i,swap]
  apply umean_congr
  intro a
  apply umean_congr
  intro g
  rw [Function.update_self,stable]
#print axioms replace

end Fresh
end

open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open Wide.Scan2754
section
variable {f : Failures} (h : usable f) (t : Carry)
def trial (x : ℕ → Answer) : ℕ → Wide.Scan2754.Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 =>
    if Wide.Scan2754.good (Wide.data h) t (x 0) then 1
    else trial (fun i => x (i+1)) n (Wide.Scan2754.next h t s k (x 0)).1 (Wide.Scan2754.next h t s k (x 0)).2
theorem trial_eq (x y : ℕ → Answer) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ)
    (eq : ∀ i < n, x i = y i) : trial h t x n s k = trial h t y n s k := by
  induction n generalizing x y s k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [trial,trial,eq 0 (by omega)]
      split
      · rfl
      · exact ih _ _ _ _ (fun i hi => eq _ (by omega))
theorem trial_binary (x : ℕ → Answer) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ) :
    trial h t x n s k = 0 ∨ trial h t x n s k = 1 := by
  induction n generalizing x s k with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      rw [trial]
      split
      · exact Or.inr rfl
      · exact ih _ _ _
end

variable {f : Failures} (h : usable f) (t : Carry)
theorem trial_mean (index : ℕ → Salt) (n : ℕ) (s : Wide.Scan2754.Cache) (k : ℕ)
    (inj : ∀ i < n, ∀ j < n, index i = index j → i = j) :
    (umean (Salt → Answer) fun g => trial h t (fun i => g (index i)) n s k) = prob h t n s k := by
  unfold prob
  induction n generalizing index s k with
  | zero => simp only [trial,scan,umean_const]
  | succ n ih =>
    cases k with
    | zero => simp only [trial,scan,umean_const]
    | succ k =>
      let shift := fun i => index (i+1)
      let post := fun (a : Answer) (g : Salt → Answer) =>
        if Wide.Scan2754.good (Wide.data h) t a then (1:ℚ)
        else trial h t (fun i => g (shift i)) n
          (Wide.Scan2754.next h t s k a).1 (Wide.Scan2754.next h t s k a).2
      have fixed (a g x) : post a (Function.update g (index 0) x) = post a g := by
        unfold post
        split
        · rfl
        refine trial_eq _ _ _ _ _ _ _ ?_
        intro i hi
        exact Function.update_of_ne (fun eq => by have e := inj (i+1) (by omega) 0 (by omega) eq; omega) _ _
      simp only [trial]
      change (umean (Salt → Answer) fun g => post (g (index 0)) g) = _
      rw [replace (index 0) post fixed,scan]
      apply umean_congr
      intro a
      have same : ∀ i < n, ∀ j < n, shift i = shift j → i = j := by
        intro i hi j hj e
        exact Nat.succ.inj (inj (i+1) (by omega) (j+1) (by omega) e)
      by_cases e : Wide.Scan2754.good (Wide.data h) t a = true
      · simp only [post,e,if_true,umean_const,add_zero]
      · simp only [post,e,Bool.false_eq_true,if_false,zero_add]
        exact ih shift _ _ same
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
