import Uniform2754ChainWarmProofTraceLagHornerMenuCode

/-! UNTESTED. A draw consumes a ticket and a split descends one
ladder level. Neither depends on the distance between consecutive
heights. This gives a smaller sufficient depth for sparse ladders. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

private theorem jump_agree (L R : ℕ) (v : ℕ → Ticket) (f g : ℕ → ℕ) (m n : ℕ)
    (same : ∀ a ≤ n, f a = g a) : jump L R v f m n = jump L R v g m n := by
  induction m generalizing n with
  | zero => exact same n le_rfl
  | succ m ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [jump, jump, ih n (fun a ha => same a (by omega))]

theorem table_stable (L R : ℕ) (V : ℕ → ℕ → Ticket) (T : Recipe) (w : Stream)
    (hs : ∀ k, T.quote 0 k = Move.draw)
    (d e h k n : ℕ) (l : List (ℕ × ℕ × Finset ℕ)) (hl : shape T h l)
    (hd : l.length+n < d) (he : l.length+n < e) :
    table L R V T w d h k n = table L R V T w e h k n := by
  induction d generalizing e h k n l with
  | zero => omega
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      simp only [table, canonicalEq]
      unfold step
      by_cases hk : k = 0
      · simp only [if_pos hk]
      simp only [if_neg hk]
      cases move : T.quote h k with
      | stop => rfl
      | draw =>
        refine sum_congr rfl fun i _ => congrArg (fun z : ℕ => roundUp 1 (min i k) k * z) ?_
        cases n with
        | zero => rfl
        | succ n =>
          simp only [jump, ih e h (k-i) n l hl (by omega) (by omega)]
      | split c =>
        by_cases hc : k ≤ c*h
        · simp only [if_pos hc]
          refine sum_congr rfl fun m _ => congrArg (fun z : ℕ => roundUp m 1 m.factorial * z) ?_
          by_cases last : k ≤ m*h
          · simp only [if_pos last]
          simp only [if_neg last]
          apply jump_agree
          intro a ha
          cases l with
          | nil =>
            have eq : h = 0 := hl
            subst h
            rw [hs] at move
            contradiction
          | cons t rest =>
            rcases t with ⟨z,u,H⟩
            rw [shape] at hl
            simp only [List.length_cons] at hd he
            exact ih e (T.down h) (k-m*h) a rest hl.2.2.2.2.2 (by omega) (by omega)
        · simp only [if_neg hc]

#print axioms table_stable
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
