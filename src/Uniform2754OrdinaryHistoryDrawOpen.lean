import Uniform2754OrdinaryHistoryDrawAverage
import Uniform2754OrdinaryExpansion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


def nearHit (a : H → Path) (w : Path) (i : ℕ) (j : H) (n : ℕ) :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
    x < size k ∧ n = Wave.amount 512 10 k x - 2
def farHit (a : H → Path) (w : Path) (i : ℕ) (j : H) (n : ℕ) :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k n

def firstBill (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (a : H → Path) (w : Path) (rule : ℕ → ℕ → Move) (depth : ℕ) :=
  let i := 28+d.val
  let F := laterMass rules fuel q z d m r b a w
  let D := ∑ j,withheld d (r j)
  let U := openOwners r b
  expanded rule (nearHit a w i) F depth 254 U (Ordinary2754.Second.need q z (i+1) 512 - D) ∅ +
    ∑ y ∈ U.filter (fun y => markAt (a y) w i 0 0),
      expanded rule (farHit a w i) (fun V => F (insert y V)) depth 254 (U.erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2-D) ∅

def nextBill (a : H → Path) (w : Path) (Y : ∀ x : Row H 8,Menu q z b x) :=
  avg fun x : Row H 8 =>
    (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a

theorem massPositive (V : Finset H) : 0 ≤ laterMass rules fuel q z d m r b a w V := by
  apply sum_nonneg
  intro f hf
  split
  · exact (remaining rules fuel q z d m r b V).low _ hf
  exact le_rfl

theorem nextPositive (Y : ∀ x : Row H 8,Menu q z b x) : 0 ≤ nextBill a w Y := by
  unfold nextBill avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  apply mul_nonneg _ (finalNN w a)
  apply sum_nonneg
  intro k hk
  split
  · exact (Y x).low _ hk
  exact le_rfl

theorem firstPositive (rule : ℕ → ℕ → Move) (depth : ℕ) :
    0 ≤ firstBill rules fuel q z d m r b a w rule depth := by
  unfold firstBill
  exact add_nonneg (expandedNN (massPositive rules fuel) ..)
    (sum_nonneg fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)

/-- Each branch now sums only over contributors explicitly drawn or split off.
    Unobserved score assignments have disappeared. -/
theorem openPrice (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    verifiedSuffix d w m a ≤ firstBill rules fuel q z d m r b a w rule depth * nextBill a w Y := by
  by_cases e : Test d w a (fun j => j ∈ m)
  · rcases beforeAverage rules fuel prior e hq v hx hy Y rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
    · apply p.trans
      apply mul_le_mul_of_nonneg_right _ (nextPositive Y)
      unfold firstBill
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)
      apply expandPaid (massPositive rules fuel) _ _ _ (Subset.refl _)
      intro j pos
      obtain ⟨k,l,u,x,hx',xu,eq⟩ := h j pos
      exact ⟨eq.symm ▸ (supported l u hx'.1 xu).1,h j pos⟩
    apply p.trans
    apply mul_le_mul_of_nonneg_right _ (nextPositive Y)
    unfold firstBill
    refine le_add_of_nonneg_of_le (expandedNN (massPositive rules fuel) ..) ?_
    refine le_trans ?_ (single_le_sum (fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)
      (mem_filter.mpr ⟨free,root⟩))
    apply expandPaid (fun _ => massPositive rules fuel _) _ _ _ (Subset.refl _)
    intro j pos
    obtain ⟨k,l,u,x,xl,xu,_,eq⟩ := h j pos
    exact ⟨eq ▸ (supported l u xl.le xu).2,h j pos⟩
  rw [verifiedSuffix,if_neg e]
  exact mul_nonneg (firstPositive ..) (nextPositive Y)
#print axioms openPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
