import Uniform2754ChainLateProofDpRoutePoint
import Uniform2754ChainLateProofDpComparison
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

variable (s : TurnSlice n) (d : Sample n j)

theorem single_mass {i : Fin n} (c h : Bool) (ht : e.val < 46)
    (site : (Event.path k d.1).site e.val = s.site)
    (pt : pointBound k e b s d i e.val) (st : stableAt k e.val (s.lane e.val b i)) :
    boxMass (s.target e.val b) (routedLane k e b s (.single i c h)) /
        debitAt k d.1 d.2.1 d.2.2.1 e.val i ≤
      s.mass e.val b * (lanePrice k e b i e.val (if c then 2049 else 1024) / 2) := by
  have far : distant ((Event.path k d.1).site e.val) (directPoint s.site s.turn c)
      (if c then 2049 else 1024) := by
    rw [site]
    cases c
    · exact alternateFar _ _
    · change distant s.site s.site 2049
      have f : forward s.site s.site = 0 := by unfold forward; omega
      exact ⟨le_rfl,.inl f,.inl f⟩
  exact box_replace _ _ i _ _ _ (site_turn_le k st ht _ (directLaneTurn s.turn c h) _
    (zero_lt_one.trans_le (debit_one _ _ _ _ _ _)) _
    (pt _ _ (by cases c <;> simp [rangeCase]) far))

theorem duo_mass {q : Bool → Fin n} (ne : q false ≠ q true)
    (site : (Event.path k d.1).site e.val = s.site) (turn : Event.turn d.1 e.val = s.turn)
    (pt : ∀ v, pointBound k e b s d (q v) (e.val+1)) :
    let debit := debitAt k d.1 d.2.1 d.2.2.1 (e.val+1)
    boxMass (s.target e.val b) (routedLane k e b s (.duo q)) /
        (debit (q s.turn) * debit (q (!s.turn))) ≤
      s.mass e.val b * (lanePrice k e b (q s.turn) (e.val+1) 1024 *
        lanePrice k e b (q (!s.turn)) (e.val+1) 1023) := by
  have far (v : Bool) := pairFar (Event.path k d.1) e.val v
  change (Event.path k d.1).dir e.val = s.turn at turn
  have inner := far s.turn
  have outer := far (!s.turn)
  simp only [Sibling,site,turn,if_pos rfl,Bool.not_eq_self,if_false] at inner outer
  have diff : q s.turn ≠ q (!s.turn) := by cases s.turn; exact ne; exact ne.symm
  exact box_replace_two _ _ _ _ diff _ _ _ _ _ _
    (zero_le_one.trans (debit_one _ _ _ _ _ _)) (point_nn _ _ _ _)
    (pt s.turn _ _ (.inr (.inl rfl)) inner) (pt (!s.turn) _ _ (.inr (.inr rfl)) outer)

#print axioms single_mass
#print axioms duo_mass
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
