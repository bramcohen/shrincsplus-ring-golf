import HeavyPairSlots2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def modeFactor (r : Row) (t : ℕ) (s : State) (mode : ℕ) :=
  if s.pending then
    if s.pending && mode == 0 then (if rebate r t s then 3 else 12)
    else (if rebate r t s then 1 else 3)
  else 4

def idleMoves (r : Row) (t : ℕ) (s : State) (i w mode : ℕ) : List Move :=
  let serves := s.pending && mode == 0
  if t == r.last || serves || s.center != 0 then
    let test := if t == r.last || (!serves && i == s.center) then Check.old else Check.skip
    [Move.mk (i + (mode == 2).toNat) false 0 s.pending test w (s.center+2) false]
  else []

theorem idle_le (r : Row) (t : ℕ) (s : State) (i w mode : ℕ) :
    grossList (idleMoves r t s i w mode) ≤ factorAt s w := by
  unfold idleMoves
  dsimp only
  split
  · simp [grossList,gross,factorAt]
  · change (0:ℚ) ≤ _
    unfold factorAt
    positivity

theorem activate_both {r : Row} {s : State} (h : Counts r s) (t i next w : ℕ) :
    grossList ([false,true].flatMap (activate r t s i next w)) ≤
      factorAt s w * (r.lanes * perSlot r t) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,gross_append]
  refine (add_le_add (activate_le h t i next w false) (activate_le h t i next w true)).trans ?_
  rw [← mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast slot_sum h) (perSlot_nn _ _)) (by unfold factorAt; positivity)

theorem moves_le {r : Row} {s : State} (h : Counts r s) (t i base mode : ℕ) :
    grossList (moves r t s i base mode) ≤
      factorAt s base * growth r t * modeFactor r t s mode := by
  let w := base * modeFactor r t s mode
  let next := i + (mode == 2).toNat
  have e : factorAt s base * growth r t * modeFactor r t s mode =
      factorAt s w * growth r t := by
    unfold factorAt w
    push_cast
    ring
  rw [e]
  change grossList (if t == r.last then idleMoves r t s i w mode else
    idleMoves r t s i w mode ++ [false,true].flatMap (activate r t s i next w)) ≤ _
  by_cases last : t = r.last
  · simp only [beq_iff_eq,last,growth,if_true,mul_one]
    exact idle_le _ _ _ _ _ _
  · simp only [beq_iff_eq,if_neg last,gross_append,growth,mul_add,mul_one]
    exact add_le_add (idle_le _ _ _ _ _ _) (activate_both h t i next w)

theorem mode_total (r : Row) (t : ℕ) (s : State) :
    ((List.range (if s.pending then 3 else 1)).map
      (fun i => (modeFactor r t s i : ℚ))).sum ≤ 4 * pendingWeight s := by
  cases p : s.pending <;> cases e : rebate r t s <;>
    norm_num [modeFactor,pendingWeight,p,e,List.range_succ]

#print axioms idle_le
#print axioms activate_both
#print axioms moves_le
#print axioms mode_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
