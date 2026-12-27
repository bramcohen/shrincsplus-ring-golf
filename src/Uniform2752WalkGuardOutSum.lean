import Uniform2752WalkGuardSteps
import Uniform2752WalkGuardInputTerm

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the sum of the unscaled fee dots over
all output rows with `l ≤ 9` is at most the sum of the charged input terms (`out_sum_le`). One
charged term of the input row `(k,i,g₀,F,G₀)` at the step `(n,t,h)` is
`C(G₀,h) 4^h C(g₀-G₀,t-h) 2^(t-h) · sample(n-t) · packet bound (A (k+n) n t) (k+n)`, taken only
when `k+n ≤ 9` (`charge`). The proof expands `dot` and `entries` (`dot_expand`), turns the nested
sums into sums over `rowsAt` and `stepsAt` (`bridge_steps`), and applies `reindex_le`. -/
namespace WarmCore.Intake.Light
open Finset Token

def charge (V : Intake.Samples) (A : WarmCore.Cube)
    (y : (Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat)) : Nat :=
  if y.1.1 + y.2.1 ≤ 9 then
    comb y.1.2.2.2.2 y.2.2.2 * 4 ^ y.2.2.2 *
        (comb (y.1.2.2.1 - y.1.2.2.2.2) (y.2.2.1 - y.2.2.2) * 2 ^ (y.2.2.1 - y.2.2.2)) *
      V y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 (y.2.1 - y.2.2.1) *
      Packet.bound (A (y.1.1 + y.2.1) y.2.1 y.2.2.1) (y.1.1 + y.2.1)
  else 0

theorem dot_expand (V : Intake.Samples) (A : WarmCore.Cube) (l i g F G : Nat) :
    Intake.dot l (Intake.entries V l i g F G) (bounds A l) =
      ∑ n ∈ range (l + 1), ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1),
        Intake.feed V l i g F G n t h * Packet.bound (A l n t) l := by
  unfold Intake.dot Intake.entries bounds
  simp only [acc_eq, Finset.sum_mul]

theorem sum_prod_filter {α β : Type} (S : Finset α) (U : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (g : α → β → Nat) :
    ∑ a ∈ S, ∑ b ∈ U.filter (p a), g a b =
      ∑ x ∈ (S ×ˢ U).filter (fun x => p x.1 x.2), g x.1 x.2 := by
  rw [Finset.sum_filter, Finset.sum_product']
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter]

theorem out_sum_le (q : Nat) (V : Intake.Samples) (A : WarmCore.Cube) (hq : q ≤ 28) :
    ∑ o ∈ rowsAt q, (if o.1 ≤ 9 then
        Intake.dot o.1 (Intake.entries V o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) (bounds A o.1)
      else 0) ≤
    ∑ y ∈ (rowsAt q ×ˢ stepsAt q).filter (fun y => y.1.1 + y.2.1 ≤ q), charge V A y := by
  refine Nat.le_trans ?_ (reindex_le q (fun ι s => charge V A (ι, s)))
  rw [← sum_prod_filter (rowsAt q) (stepsAt q)
    (fun o s => s.1 ≤ o.1 ∧ o.2.2.2.2 + s.2.2 ≤ 1)
    (fun o s => charge V A ((o.1 - s.1, o.2.1, o.2.2.1 + s.2.1, o.2.2.2.1, o.2.2.2.2 + s.2.2), s))]
  apply Finset.sum_le_sum
  rintro ⟨l, i, g, F, G⟩ ho
  have hlq : l ≤ q := by
    simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
    omega
  by_cases hl : l ≤ 9
  · simp only [if_pos hl]
    rw [dot_expand]
    have hb := bridge_steps q l hlq
      (fun s => Intake.feed V l i g F G s.1 s.2.1 s.2.2 * Packet.bound (A l s.1 s.2.1) l)
    refine Nat.le_trans (Nat.le_of_eq hb) ?_
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_subset (s₁ := (stepsAt q).filter
        (fun s => s.1 ≤ l ∧ G + s.2.2 ≤ 1)) ?sub ?zero).symm) ?main
    case sub =>
      intro s hs
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩
    case zero =>
      rintro ⟨n, t, h⟩ hs hn
      simp only [Finset.mem_filter] at hs hn
      have hc : 1 < G + h := by
        by_contra hc
        exact hn ⟨hs.1, hs.2, by omega⟩
      simp only [Intake.feed, if_pos hc, Nat.zero_mul]
    case main =>
      refine Nat.le_of_eq (Finset.sum_congr rfl ?_)
      rintro ⟨n, t, h⟩ hs
      simp only [Finset.mem_filter] at hs
      obtain ⟨_, h1, h2⟩ := hs
      have hc : ¬ 1 < G + h := by omega
      have e : l - n + n = l := by omega
      simp only [charge, Intake.feed, if_neg hc, e, if_pos hl]
  · simp only [if_neg hl]
    exact Nat.zero_le _

#print axioms dot_expand
#print axioms sum_prod_filter
#print axioms out_sum_le
end WarmCore.Intake.Light
