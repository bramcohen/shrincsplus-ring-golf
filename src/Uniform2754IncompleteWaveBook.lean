import Uniform2754IncompleteWaveOfferSum
import Uniform2754IncompleteTerminalDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal (avgOver)
variable {k : Fin 3} {B : ℕ} {ι : Type}

/-- A finite weighted family of suffix witnesses. A single event may
require contributions from several different sets of owners. -/
structure Book (ι : Type) (k : Fin 3) (n B : ℕ) where
  indices : Finset (Fin n) → Finset (Fin n) → Finset ι
  item : ι → Offer n
  valid : ∀ s ∈ liveOwners n, ∀ L ∈ s.powerset, ∀ i ∈ indices s L, (item i).Valid B s L
  cover : ∀ z : Bucket n × Ticket, Event.regular k z.1 z.2 →
    1 ≤ ∑ s ∈ liveOwners n, ∑ L ∈ s.powerset, ∑ i ∈ indices s L,
      ((item i).weight : ℚ) * Masks.ind ((item i).fits k B s z)
  paid : ∀ s ∈ liveOwners n, ∀ L ∈ s.powerset,
    (∑ i ∈ indices s L, (item i).amount s) ≤ (bill B (s.card-L.card) L.card : ℚ)

theorem Book.bound (book : Book ι k n B) (Q : Ticket → Prop) (H : Family n)
    (stop : B ≤ 44) :
    probability (fun z : Bucket n × Ticket =>
      Event.regular k z.1 z.2 ∧ Q z.2 ∧ history H z.1) ≤
      ∑ s ∈ liveOwners n, ∑ L ∈ s.powerset, ∑ i ∈ book.indices s L,
        ((book.item i).weight : ℚ) * probability ((book.item i).event k t B s Q H) := by
  let F := fun (z : Bucket n × Ticket) => ∑ s ∈ liveOwners n, ∑ L ∈ s.powerset,
    ∑ i ∈ book.indices s L, ((book.item i).weight : ℚ) *
      Masks.ind ((book.item i).event k t B s Q H z)
  refine le_trans (b:=avg F) ?_ ?_
  · apply avgMono
    intro z
    unfold Masks.ind
    split
    · rename_i h
      obtain ⟨reg,q,p⟩ := h
      refine (book.cover z reg).trans ?_
      unfold F
      refine sum_le_sum fun s _ => sum_le_sum fun L _ => sum_le_sum fun i _ => ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold Masks.ind
      split
      · rename_i fit
        have yes : (book.item i).event k t B s Q H z :=
          ⟨⟨⟨⟨q,fun j _ _ => reg.1 j (by omega)⟩,fit.1⟩,p,fit.2.1⟩,fit.2.2⟩
        rw [if_pos yes]
      split <;> norm_num
    unfold F
    refine sum_nonneg fun s _ => sum_nonneg fun L _ => sum_nonneg fun i _ => ?_
    unfold Masks.ind
    split <;> positivity
  exact le_of_eq (by simp only [F,avgOver,avgTimes,probability])

#print axioms Book.bound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
