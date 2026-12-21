import Uniform2754LatePrefixDrawFold
import Uniform2754LatePrefixPlanBound
import Uniform2754LatePrefixPhysical
import Uniform2754LatePrefixRegistry

/-! Group one day's choices by survivor set, then by fresh bits.
Each plan pays the rate for its specific lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
structure Choice (n : ℕ) where
  keep : Finset (Fin n)
  draw : Draw
  plan : Plan n

variable {r : Row} {t : ℕ} {s : State} {B K : Finset (Fin n)} {d : Fin n → ℕ}
variable (a : Bool)

def optionsAt (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ)
    (S : Finset (Fin n)) :=
  (legalDraws r t s S.card).flatMap fun b =>
    (plans r t s S.card (b.mode s.pending a) (pools r t B d)).map (Choice.mk S b)

def physicalChoices (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ)
    (K : Finset (Fin n)) := K.powerset.toList.flatMap (optionsAt a r t s B d)

def Choice.cost (r : Row) (t : ℕ) (s : State) (d : Fin n → ℕ)
    (μ : Fin n → ℕ) (l : List (Fin n)) (price : Price) (f : State → ℚ) (u : Choice n) :=
  u.draw.weight s.pending (rebate r t s) a *
    Plan.cost r t s u.keep.card (u.draw.mode s.pending a) d
      (resume price r t f s (splitAt μ u.keep l s.marks)) u.plan

theorem options_bound (inv : Inventory r t s B d) (S : Finset (Fin n))
    (μ : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (price : Price) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    ((optionsAt a r t s B d S).map (Choice.cost a r t s d μ l price f)).sum ≤
      remaining price r t f s (partitionMarks μ (S ∩ l.toFinset) l) (S \ l.toFinset).card := by
  have size : (S \ l.toFinset).card + (partitionMarks μ (S ∩ l.toFinset) l).active.length =
      S.card := by
    rw [marked_length μ _ _ hl,inter_comm l.toFinset,inter_assoc,inter_self]
    exact card_sdiff_add_card_inter _ _
  rw [remaining,←draw_fold price r t f s S.card a _ _ size,optionsAt,sum_bind]
  apply List.sum_le_sum
  intro b _
  rw [List.map_map]
  let F := resume price r t f s (splitAt μ S l s.marks)
  have pos (v : Move) : 0 ≤ F v := resume_nn _ _ _ _ _ _ _ nn
  have le := plans_bound inv S.card (b.mode s.pending a) F pos
  have paid := mul_le_mul_of_nonneg_left le (draw_weight s.pending (rebate r t s) a b)
  rw [mul_list_sum,List.map_map] at paid
  exact paid

#print axioms options_bound
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
