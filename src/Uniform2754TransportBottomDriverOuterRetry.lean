import Uniform2754TransportBottomDriverOuterDecoder
import Uniform2754TransportBottomDriverOuterTier
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

end Physical
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

end Fresh
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

end Fresh
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

variable {f : Failures} (h : usable f) (t : Carry)
def failAt (r : Salt) (g : Salt → Answer) : ℚ :=
  1 - trial h t (fun i => g (r+i)) (2^26) (f.top,∅) 26
theorem inject (r : Salt) : ∀ i < 2^26, ∀ j < 2^26, r + (i : ℕ) = r + (j : ℕ) → i = j := by
  intro i hi j hj e
  have z := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i < 2^92),
    Nat.mod_eq_of_lt (by omega : j < 2^92)] at z
  exact z
theorem one_mean (r : Salt) :
    umean (Salt → Answer) (failAt h t r) = 1 - Wide.Scan2754.tries h t := by
  have e := trial_mean h t (fun i => r+i) (2^26) (f.top,∅) 26 (inject r)
  unfold failAt Wide.Scan2754.tries
  rw [← e]
  have sm (A : Type) [Fintype A] [Nonempty A] (p : A → ℚ) :
      (umean A fun a => 1 - p a) = 1 - umean A p := by
    have k := umean_add (fun a => 1 - p a) p
    simp only [sub_add_cancel,umean_const] at k
    exact eq_sub_of_add_eq k.symm
  exact sm _ _
theorem one_bound (r : Salt) :
    umean (Salt → Answer) (failAt h t r) ≤ 1/2^272 := by
  rw [one_mean]
  exact Wide.Scan2754.once _ _

end Fresh
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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
    (seen : (I → A) → Finset I) (price : I → A → ℚ)
theorem by_row (fixed : ∀ g i a, i ∈ seen (Function.update g i a) ↔ i ∈ seen g) (i : I) :
    (umean (I → A) fun g => if i ∈ seen g then price i (g i) else 0) =
    umean (I → A) fun g => if i ∈ seen g then umean A (price i) else 0 := by
  rw [refresh i]
  apply umean_congr
  intro g
  by_cases ok : i ∈ seen g
  · simp only [fixed,if_pos ok,Function.update_self]
  · simp only [fixed,if_neg ok,umean_const]
theorem row_price (fixed : ∀ g i a, i ∈ seen (Function.update g i a) ↔ i ∈ seen g)
    (q : ℕ) (size : ∀ g, (seen g).card ≤ q) (cap : ℚ) (nn : 0 ≤ cap)
    (per : ∀ i, umean A (price i) ≤ cap) :
    (umean (I → A) fun g => ∑ i ∈ seen g, price i (g i)) ≤ q * cap := by
  have collapse (S : Finset I) (p : I → ℚ) :
      (∑ i, if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  conv_lhs => arg 2; ext g; rw [←collapse]
  rw [umean_sum _ (fun i g => if i ∈ seen g then price i (g i) else 0)]
  simp_rw [by_row seen price fixed]
  rw [←umean_sum _ (fun i g => if i ∈ seen g then umean A (price i) else 0)]
  refine le_trans ?_ (umean_const (I → A) ((q:ℚ)*cap)).le
  apply umean_mono
  intro g
  rw [collapse]
  refine (sum_le_sum (fun i _ => per i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size g)) nn

end Fresh
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

open _root_.Alias29.TableRun
abbrev Driver := Adv Salt Message Answer
variable (δ : Dig) (r : Starts) (H : DigTab)
def visited : ℕ → Driver → Finset Message
  | 0,_ => ∅
  | _+1,.done => ∅
  | n+1,.other k => visited n k
  | n+1,.hq s m k => insert m (visited n (k (H (s,m))))
  | n+1,.sign m k => insert m (visited n (k (opening δ r H m)))
theorem length (q : ℕ) (A : Driver) : (visited δ r H q A).card ≤ q := by
  induction q generalizing A with
  | zero => simp [visited]
  | succ q ih =>
    cases A with
    | done => simp [visited]
    | other k => exact (ih k).trans (Nat.le_succ _)
    | hq s m k =>
      rw [visited]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
    | sign m k =>
      rw [visited]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
theorem same_open (J : DigTab) (m : Message) (eq : ∀ s, H (s,m) = J (s,m)) :
    opening δ r H m = opening δ r J m := by
  unfold opening Projection.chosen
  rw [ewalk_congr δ m (r m) (V:=H) (V':=J) _ _ _ (fun s _ => eq s)]
  exact congrArg (Option.bind _) (funext fun s => by rw [eq])
theorem first (J : DigTab) (m : Message)
    (eq : ∀ s l, l ≠ m → H (s,l) = J (s,l)) (q : ℕ) (A : Driver) :
    m ∈ visited δ r H q A ↔ m ∈ visited δ r J q A := by
  induction q generalizing A with
  | zero => rfl
  | succ q ih =>
    cases A with
    | done => rfl
    | other k => exact ih k
    | hq s l k =>
      rw [visited,visited,mem_insert,mem_insert]
      by_cases h : l = m
      · simp [h]
      rw [eq s l h,ih]
    | sign l k =>
      rw [visited,visited,mem_insert,mem_insert]
      by_cases h : l = m
      · simp [h]
      rw [same_open δ r H J l (fun s => eq s l h),ih]

end Fresh
end
noncomputable section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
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

abbrev Rows := Message → Salt → Answer
def decodeAt (dec : Answer → Option Answer) (g : Rows) : DigTab := fun z => dec (g z.2 z.1)
variable {f : Failures} (h : usable f) (t : Carry) (r : Starts)
    (δ : Dig) (dec : Answer → Option Answer) (q : ℕ)
def retryLoss (visit : Rows → Finset Message) (g : Rows) :=
  ∑ m ∈ visit g, failAt h t (r m) (g m)
theorem predictable (visit : Rows → Finset Message)
    (fixed : ∀ g m v, m ∈ visit (Function.update g m v) ↔ m ∈ visit g)
    (size : ∀ g, (visit g).card ≤ q) :
    umean Rows (retryLoss h t r visit) ≤ (q:ℚ)*(1/2^272) :=
  row_price visit (fun m => failAt h t (r m)) fixed q size _ (by positivity) (fun m => one_bound _ _ _)
def visits (A : Driver) (g : Rows) := visited δ r (decodeAt dec g) q A
theorem fixed (A : Driver) (g : Rows) (m : Message) (v : Salt → Answer) :
    m ∈ visits r δ dec q A (Function.update g m v) ↔ m ∈ visits r δ dec q A g := by
  apply first
  intro s l ne
  simp only [decodeAt,Function.update_of_ne ne]
theorem retry_price (A : Driver) :
    umean Rows (retryLoss h t r (visits r δ dec q A)) ≤ (q:ℚ)*(1/2^272) :=
  predictable h t r q _ (fixed r δ dec q A) (fun _ => length _ _ _ _ _)

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
