import Uniform2754TransportBottomDriverOuterRows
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
#print axioms first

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
#print axioms retry_price

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
