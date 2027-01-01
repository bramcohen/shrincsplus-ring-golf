import HeavyMoveCharge2752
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


def restSlots (r : Row) (s : State) (a c : Bool) :=
  s.slots r c - (a == c).toNat

def pairPart (r : Row) (t : ℕ) (s : State) (a : Bool) (next w age : ℕ) (c : Bool) :=
  let m := restSlots r s a c
  if (c || age >= 8) && m > 0 then
    let u := s.total r t a (t+1) 1024 (s.slots r a)
    let v := s.total r t c (t+1) 1023 m
    [Move.mk next true (a.toNat+c.toNat) s.pending .skip (w*u*v) (s.center+2+96) true]
  else []

def factorAt (s : State) (w : ℕ) := (w:ℚ)/2^(s.center+2)

theorem pair_part_le (r : Row) (t : ℕ) (s : State) (a : Bool) (next w age : ℕ) (c : Bool) :
    grossList (pairPart r t s a next w age c) ≤
      factorAt s w * (s.slots r a * pairRate r t) * restSlots r s a c := by
  unfold pairPart
  dsimp only
  split
  · simp only [grossList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pair_bound]
    have hu := total_rate r s t a (t+1) 1024 (s.slots r a)
    have hv := total_rate r s t c (t+1) 1023 (restSlots r s a c)
    have e := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 5))
      hv (by positivity) (by unfold pt; positivity)
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (w:ℚ)/2^(s.center+2))).trans_eq ?_
    unfold factorAt pairRate
    ring
  · change (0:ℚ) ≤ _
    unfold factorAt pairRate pt
    positivity

theorem pair_slots {r : Row} {s : State} (h : Counts r s) (t : ℕ) (a : Bool)
    (ha : s.slots r a ≠ 0) (next w age : ℕ) :
    grossList ([false,true].flatMap (pairPart r t s a next w age)) ≤
      factorAt s w * (s.slots r a * pairRate r t) * ((r.lanes-1:ℕ):ℚ) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,gross_append]
  refine (add_le_add (pair_part_le _ _ _ _ _ _ _ false)
    (pair_part_le _ _ _ _ _ _ _ true)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold factorAt pairRate pt; positivity)
  unfold restSlots
  exact_mod_cast slot_rest h a ha

theorem activate_le {r : Row} {s : State} (h : Counts r s) (t i next w : ℕ) (a : Bool) :
    grossList (activate r t s i next w a) ≤ factorAt s w * (s.slots r a * perSlot r t) := by
  have p := perSlot_nn r t
  unfold activate
  dsimp only
  split
  · change (0:ℚ) ≤ _
    unfold factorAt
    positivity
  rename_i ha
  rw [gross_append]
  let age := if t < r.start then t else t-r.start
  have d := direct_bound r t s a next w (s.center+2) (s.slots r a)
  have b := pair_slots h t a ha next w age
  refine le_trans (b:=factorAt s w * (s.slots r a * directRate r t) +
    factorAt s w * (s.slots r a * pairRate r t) * ((r.lanes-1:ℕ):ℚ)) (add_le_add ?_ ?_) ?_
  · split
    · exact d
    · change (0:ℚ) ≤ _
      unfold factorAt directRate pt
      positivity
  · split
    · exact b
    · change (0:ℚ) ≤ _
      unfold factorAt pairRate pt
      positivity
  · unfold perSlot
    exact le_of_eq (by ring)

#print axioms pair_part_le
#print axioms pair_slots
#print axioms activate_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
