import Uniform2754OrdinaryHistoryProbePickOne
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

def ordered (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → Finset H → ℕ → (Wide.History2754.Plan H → ℚ) → ℚ
  | 0,_,_,_,f => f (fun _ => none)
  | n+1,h,S,k,f =>
    if k=0 then f (fun _ => none) else
    match rule h k with
    | .stop => f (fun _ => none)
    | .draw =>
      ∑ i ∈ S,∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        ∑ t ∈ supportedAt J C v,
          ordered J C rule n h (S.erase i) (k-v) (fun q => f (attach (onePlan i t) q))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1), (∑ v : Fin m ↪ H,
          let U := univ.image v
          if U ⊆ S then ∑ z ∈ Fintype.piFinset (fun _ : Fin m => supportedAt J C h),
            if k ≤ m*h then f (writeAt v z) else
            ordered J C rule n (belowHeight J C h) (S \ U) (k-m*h)
              (fun q => f (attach (writeAt v z) q))
          else 0) / m.factorial
      else f (fun _ => none)

theorem policy (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (run J C rule n h S k) f = ordered J C rule n h S k f := by
  induction n generalizing h S k f with
  | zero => rw [run,ordered,evalUnit]
  | succ n ih =>
    rw [ordered]
    by_cases pos : k=0
    · rw [run,if_pos pos,if_pos pos,evalUnit]
    rw [if_neg pos]
    cases use : rule h k with
    | stop => rw [run,if_neg pos,use];exact evalUnit _
    | draw =>
      rw [evalDraw C rule n S f pos use]
      dsimp only
      simp_rw [oneAt,ih]
    | split c =>
      by_cases room : k ≤ c*h
      · rw [evalSplit C rule n S f pos use room]
        dsimp only
        rw [if_pos room]
        apply sum_congr rfl
        intro m _
        apply congrArg (· / (m.factorial:ℚ))
        apply sum_congr rfl
        intro v _
        simp only [card_image_of_injective _ v.injective,card_univ,Fintype.card_fin]
        split
        · rw [assignSum]
          simp_rw [ih]

        rfl
      rw [run,if_neg pos,use]
      dsimp only
      rw [if_neg room,if_neg room,evalUnit]

#print axioms policy
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
