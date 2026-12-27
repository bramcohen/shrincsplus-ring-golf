import Uniform2752WalkGuardSlotsSum
import Uniform2752WalkGuardSlotsRow
import Uniform2752WalkGuardOutLow

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.1–4.2 of the note Uniform2754WorkerThreeWalkGuard: the live and the rejected entries
of the next state. Each entry read from a fee slot is either kept as a live entry (`eligible` of
the clipped state) or rejected into the old mass (`reject`), never both, so together they are at
most the `read` entry (`live_reject_entry`). The sum is then bounded exactly as in `live_next`
(`live_reject`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem live_reject_entry (late : Nat) (R : Bank) (k i g c F G C : Nat) :
    eligible (clip late R) k i g c F G C + reject (clip late R) R k i g c F G C ≤
      (if k + i ≤ 9 then read R k i g c F G C else 0) := by
  unfold eligible reject clip Flow.trim
  by_cases h9 : k + i ≤ 9
  · have h9' : ¬ k + i > 9 := by omega
    by_cases hF : i < F <;> by_cases hl : read R k i g c F G C < late <;>
      simp [h9, h9', hF, hl]
  · have h9' : k + i > 9 := by omega
    simp [h9, h9']

theorem live_reject (W : Occupancy) (q a b late : Nat) (M : WarmCore.Cube) (hq : q ≤ 28)
    (hen : ∀ o ∈ rowsAt q, o.1 ≤ 9 →
      Flow.enough (Flow.sample W q a b) (bounds M) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 = true) :
    (accumulate (fun k => gross (eligible (clip late (rows q a b W (pairs M)))) q k) (q + 1) +
      accumulate (fun k => gross (reject (clip late (rows q a b W (pairs M)))
        (rows q a b W (pairs M))) q k) (q + 1)) * 2 ^ 500 ≤
      ∑ o ∈ rowsAt q, (if o.1 ≤ 9 then
        dot o.1 (Intake.entries (Flow.sample W q a b) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2)
          (bounds M o.1) else 0) + 2 ^ 17 * 20 * 2 ^ 500 := by
  set R := rows q a b W (pairs M) with hR
  have h1 : accumulate (fun k => gross (eligible (clip late R)) q k) (q + 1) +
      accumulate (fun k => gross (reject (clip late R) R) q k) (q + 1) ≤
      ∑ x ∈ (entriesAt q).filter (fun x => x.1 + x.2.1 ≤ 9),
        read R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
    rw [bridge_gross, bridge_gross, ← Finset.sum_add_distrib, Finset.sum_filter]
    apply Finset.sum_le_sum
    rintro ⟨k, i, g, c, F, G, C⟩ _
    exact live_reject_entry late R k i g c F G C
  have h2 := Nat.le_trans h1 (read_sum_le q R)
  refine Nat.le_trans (Nat.mul_le_mul_right _ h2) ?_
  rw [Finset.sum_mul]
  have per : ∀ o ∈ rowsAt q,
      (if o.1 ≤ 9 then ∑ j ∈ range (2 * o.1 + 2),
        WarmCore.Bits.part 1024 (R o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) j else 0) * 2 ^ 500 ≤
      (if o.1 ≤ 9 then
        dot o.1 (Intake.entries (Flow.sample W q a b) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2)
          (bounds M o.1) else 0) + 20 * 2 ^ 500 := by
    intro o ho
    by_cases h9 : o.1 ≤ 9
    · rw [if_pos h9, if_pos h9]
      have h := Shadow.slots_row (Flow.sample W q a b) M o.1 o.2.1 o.2.2.1
        o.2.2.2.1 o.2.2.2.2 h9 (hen o ho h9)
      have hw : Shadow.width o.1 ≤ 20 := by unfold Shadow.width; omega
      have e : R o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 =
          Packet.fee o.1 (dot o.1 (Intake.entries (Flow.sample W q a b) o.1 o.2.1 o.2.2.1
            o.2.2.2.1 o.2.2.2.2) (fun n t => Packet.join (M o.1 n t) o.1)) := by
        simp only [hR, rows, Flow.price, Flow.memo_eq, pairs]
        rfl
      rw [e]
      have e2 : 2 * o.1 + 2 = Shadow.width o.1 := by unfold Shadow.width; omega
      rw [e2]
      refine Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _)
    · rw [if_neg h9, if_neg h9]
      simp
  refine Nat.le_trans (Finset.sum_le_sum per) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hc := rowsAt_card q hq
  rw [Nat.mul_assoc (2 ^ 17)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

#print axioms live_reject
end WarmCore.Intake.Light
