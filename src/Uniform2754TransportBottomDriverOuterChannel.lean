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
#print axioms channel_congr

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
