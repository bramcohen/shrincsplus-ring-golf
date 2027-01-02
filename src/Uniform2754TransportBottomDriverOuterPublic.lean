import Uniform2754TransportBottomDriverOuterLift
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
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

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] msg frame tab
section
variable {sz : Sizes} {D : Type}

variable (δ : Dig) (r : Starts) (H H' : DigTab) (m : Message) (c c' : Channel sz D)
    (x : D → _root_.Uniform2754.Menu.Label)
theorem channel_congr (decode : Query → Option (Salt × Message)) (q : ℕ) (pg : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (gr : c.grant = c'.grant) (pl : c.payload = c'.payload) (ot : c.other = c'.other)
    (same : ∀ s l, l ≠ m → H (s,l) = H' (s,l))
    (fb : ∀ s l, l ≠ m → ∀ a, decode a = some (s,l) → ∀ hist v,
      c.fiber hist a v (H (s,l)) = c'.fiber hist a v (H' (s,l))) :
    m ∈ visited δ r H q (c.proj x decode pg es rel).player ↔
      m ∈ visited δ r H' q (c'.proj x decode pg es rel).player := by
  induction q generalizing pg es rel with
  | zero => rfl
  | succ q ih =>
    cases pg with
    | done => rfl
    | ask a k =>
      rw [Channel.ask_proj,Channel.ask_proj]
      cases e : decode a with
      | none =>
        simp only [Channel.ordinary_branch,visited,ot]
        exact ih _ _ _
      | some j =>
        rcases j with ⟨s,l⟩
        simp only [Channel.frame_branch,visited,mem_insert]
        by_cases h : l = m
        · simp [h]
        simp only [fb s l h a e]
        exact or_congr_right (ih _ _ _)
    | sign l k =>
      simp only [Channel.sign_proj,Channel.sign_branch,visited,mem_insert,gr,pl]
      by_cases h : l = m
      · simp [h]
      rw [same_open δ r H H' l (fun s => same s l h)]
      exact or_congr_right (ih _ _ _)
end

variable {sz : Sizes} {D : Type}

structure Public (c : FibTab → Channel sz D) : Prop where
  gr : ∀ i j, (c i).grant = (c j).grant
  pl : ∀ i j, (c i).payload = (c j).payload
  ot : ∀ i j, (c i).other = (c j).other
  fb : ∀ i j s l a, frame a = some (s,l) → ∀ es v y, i ((s,l),y) = j ((s,l),y) →
    (c i).fiber es a v y = (c j).fiber es a v y
variable (c : FibTab → Channel sz D) (p : Public c)
    (x : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool)
    (dec : BitVec 256 → Option Answer) (δ : Dig) (r : Starts) (q : ℕ)
def playerOf (fib : FibTab) := ((c fib).proj x frame pg [] (fun _ => false)).player
include p in
theorem actual_fixed (g : Rows) (m : Message) (v : Salt → Answer) :
    m ∈ observed dec δ r q (playerOf c x pg) (Function.update g m v) ↔
      m ∈ observed dec δ r q (playerOf c x pg) g := by
  apply channel_congr _ _ _ _ _ _ _ _ frame _ _ _ _ (p.gr _ _) (p.pl _ _) (p.ot _ _)
  · intro s l ne
    simp only [rawH,Function.update_of_ne ne]
  · intro s l ne a e es u
    simp only [rawH,Function.update_of_ne ne]
    apply p.fb _ _ s l _ e
    simp only [fill,Function.update_of_ne ne]
include p in
theorem actual_same (fib : FibTab) (H : DigTab) :
    visited δ r H q (playerOf c x pg fib) = visited δ r H q (playerOf c x pg (fill (combined fib H))) := by
  ext m
  apply channel_congr _ _ _ _ _ _ _ _ frame _ _ _ _ (p.gr _ _) (p.pl _ _) (p.ot _ _)
  · intros; rfl
  · intro s l ne a e es u
    apply p.fb _ _ s l _ e
    rfl
variable {f : Failures} (h : usable f) (t : Carry)
include p in
theorem actual_price :
    (expectedValue (SF dec) fun fib => expectedValue (ST dec) fun H =>
      ENNReal.ofReal (debit δ r q h t (playerOf c x pg) fib H:ℝ)) ≤
         ENNReal.ofReal (((q:ℚ)*(1/2^272):ℚ):ℝ) :=
  lift_price _ _ _ _ _ _ _ (actual_fixed c p x pg dec δ r q) (actual_same c p x pg δ r q)
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
