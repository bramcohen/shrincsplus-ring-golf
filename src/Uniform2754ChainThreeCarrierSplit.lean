import Uniform2754ChainThreeCarrier
import Uniform2754ChainThreeTargetAverage
import Uniform2754ChainThreeReleaseSites

/-!
The restart split in Uniform2754WorkerThreeRestarts.matrices and named.
Keep the target and all common rank tests in the integrand. In the free
case only invariance under flipping the first carrier direction is needed
after the visit/send choice is supplied separately.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

namespace Grant.CarrierSplit

abbrev Target := Fin 12 → Bool
abbrev Tail := Fin 11 → Bool

def prepend (b : Bool) (z : Tail) : Target := Fin.cons b z

theorem targetSplit (f : Target → ℚ) :
    avg f = (avg (fun z : Tail => f (prepend false z)) +
      avg (fun z : Tail => f (prepend true z))) / 2 := by
  let e : Bool × Tail ≃ Target := Fin.consEquiv (fun _ => Bool)
  rw [avgCongr e.symm, avgProd]
  change avg (fun b : Bool => avg (fun z : Tail => f (prepend b z))) = _
  rw [avg, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, add_comm]

theorem pairAvg {α : Type} [Fintype α] (f g : α → ℚ) :
    avg (fun x => (f x + g x) / 2) = (avg f + avg g) / 2 := by
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  ring

/-- A nonempty carrier send mask is equivalent to not visiting on the
first turn. This includes a first send that loses its rank test. -/
theorem maskNonempty {start stop : ℕ} (h : start ≤ stop) :
    2^stop - 2^start ≠ (0 : ℕ) ↔ stop ≠ start := by
  constructor
  · rintro hn rfl
    exact hn (Nat.sub_self _)
  · intro ne
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show start < stop by omega)
    omega

def part (forced : Bool) (f : Bool → Target → ℚ) (b : Bool) : ℚ :=
  if forced then avg (fun z : Tail => f b (prepend b z)) else avg (f b)

theorem targetParts (forced : Bool) (f : Bool → Target → ℚ) :
    avg (fun y : Target => if forced then f (y 0) y else (f false y + f true y) / 2) =
      (part forced f false + part forced f true) / 2 := by
  cases forced
  · exact pairAvg (f false) (f true)
  · rw [targetSplit]
    simp [part, prepend]

/-- Pair an unrestricted carrier with its first-turn flip. -/
theorem freeParts {α : Type} [Fintype α] (flip : α → α) (inv : Function.Involutive flip)
    (send : α → Bool) (sw : ∀ z, send (flip z) = !(send z))
    (f : Bool → α → ℚ) (stable : ∀ b z, f b (flip z) = f b z) :
    avg (fun z => f (send z) z) = (avg (f false) + avg (f true)) / 2 := by
  let g := fun z => f (send z) z
  have same : avg g = avg (fun z => g (flip z)) := avgCongr inv.toPerm g
  have both : avg g + avg (fun z => g (flip z)) = avg (f false) + avg (f true) := by
    rw [← avgPlus, ← avgPlus]
    apply congrArg avg
    funext z
    simp only [g, sw, stable]
    cases send z <;> simp [add_comm]
  rw [← same] at both
  change avg g = _
  linarith

theorem joint {α : Type} [Fintype α] (forced : Bool)
    (flip : α → α) (inv : Function.Involutive flip) (send : Target → α → Bool)
    (fixed : forced = true → ∀ y z, send y z = y 0)
    (sw : forced = false → ∀ y z, send y (flip z) = !(send y z))
    (f : Bool → Target → α → ℚ)
    (stable : forced = false → ∀ b y z, f b y (flip z) = f b y z) :
    avg (fun y => avg (fun z => f (send y z) y z)) =
      (part forced (fun b y => avg (f b y)) false +
       part forced (fun b y => avg (f b y)) true) / 2 := by
  rw [← targetParts]
  apply congrArg avg
  funext y
  cases h : forced
  · exact freeParts flip inv (send y) (sw h y) (fun b => f b y) (fun b => stable h b y)
  · simp only [fixed h, if_true]

theorem halfSize : Fintype.card Tail = 2048 ∧ Fintype.card Target = 4096 := by
  simp only [Tail, Target, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

#print axioms targetParts
#print axioms freeParts
#print axioms joint

variable {k : Fin 3} (j : Fin 44) (hj : j.val ≤ 27) (s : Fin 3)

/-- Equality of the centered directions is a send, independently of the rank.
In the oriented frame the first target direction is the complement of leaves. -/
def sends (r : Ticket) (z : Tape k) : Bool :=
  !(Bool.xor (centerBit j s r z 0) (Event.turn r (j.val+1)))

theorem forcedSend (h : Ordinary2754.Triple.near s = 1) (r : Ticket) (z : Tape k) :
    sends j s r z = !(leaves j r) := by
  unfold sends centerBit
  rw [if_pos (show 0 < Ordinary2754.Triple.near s by omega)]
  have eq : (firstFrame k r j.val).turnBit false = !(Event.turn r j.val) := by
    change (if !(Event.turn r j.val) then true else false) = _
    cases Event.turn r j.val <;> rfl
  rw [eq]
  rfl

theorem freeSend (h : Ordinary2754.Triple.near s ≠ 1) (r : Ticket) (z : Tape k) :
    sends j s r (flip (start j hj) z) = !(sends j s r z) := by
  have hn : Ordinary2754.Triple.near s ≤ 1 := by
    unfold Ordinary2754.Triple.near
    split <;> decide
  have age : j.val+1+0 < 44 := by omega
  have zbit (u : Tape k) : centerBit j s r u 0 = u.1.2 (start j hj) := by
    rw [centerBit, if_neg (by omega : ¬ 0 < Ordinary2754.Triple.near s), dif_pos age]
    rfl
  unfold sends
  rw [zbit, zbit]
  simp only [flip, if_true]
  cases z.1.2 (start j hj) <;> cases Event.turn r (j.val+1) <;> rfl

/-- The target direction is fixed by the supplied normalized continuation.
No invariance of the named price under changing that direction is assumed. -/
theorem carrierSplit (r : Target → Ticket)
    (oriented : ∀ y, (!(leaves j (r y))) = y 0)
    (f : Bool → Target → Tape k → ℚ)
    (stable : Ordinary2754.Triple.near s ≠ 1 →
      ∀ b y z, f b y (flip (start j hj) z) = f b y z) :
    avg (fun y => avg (fun z => f (sends j s (r y) z) y z)) =
      (part (decide (Ordinary2754.Triple.near s = 1)) (fun b y => avg (f b y)) false +
       part (decide (Ordinary2754.Triple.near s = 1)) (fun b y => avg (f b y)) true) / 2 := by
  refine joint _ _ (flipInv (start j hj)) (fun y => sends j s (r y)) ?_ ?_ f ?_
  · intro h y z
    exact (forcedSend j s (of_decide_eq_true h) (r y) z).trans (oriented y)
  · intro h y z
    exact freeSend j hj s (of_decide_eq_false h) (r y) z
  · intro h
    exact stable (of_decide_eq_false h)

/-- Split the already observed δ bits from the rest at a fixed earlier head.
For j=4,5,6 the value of δ is 7-j. -/
theorem atHead (δ : ℕ) (h : δ ≤ 12) (f : Target → ℚ) :
    avg (fun p : Fin δ → Bool => avg (fun z : Fin (12-δ) → Bool =>
      f (Project.Opening.joinHead p z))) = avg f :=
  (Project.Opening.headSplit h f).symm

/-- Use both parts of the continuation at the actual head split. The
functional f can contain the product of all three named-role charges. -/
theorem restartAverage (lo : 4 ≤ j.val) (hi : j.val ≤ 6) (r : Target → Ticket)
    (oriented : ∀ y, (!(leaves j (r y))) = y 0)
    (f : Bool → Target → Tape k → ℚ)
    (stable : Ordinary2754.Triple.near s ≠ 1 →
      ∀ b y z, f b y (flip (start j hj) z) = f b y z) :
    avg (fun p : Fin (7-j.val) → Bool => avg (fun q : Fin (12-(7-j.val)) → Bool =>
      let y : Target := Project.Opening.joinHead p q
      avg (fun z => f (sends j s (r y) z) y z))) =
      (part (decide (Ordinary2754.Triple.near s = 1)) (fun b y => avg (f b y)) false +
       part (decide (Ordinary2754.Triple.near s = 1)) (fun b y => avg (f b y)) true) / 2 := by
  have range : 1 ≤ 7-j.val ∧ 7-j.val ≤ 3 := by omega
  exact (atHead (7-j.val) (by omega)
    (fun y => avg (fun z => f (sends j s (r y) z) y z))).trans
    (carrierSplit j hj s r oriented f stable)

#print axioms restartAverage
#print axioms maskNonempty
#print axioms halfSize
#print axioms carrierSplit
#print axioms atHead

end Grant.CarrierSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
namespace Coins
open PhysicalRanks Paired

variable {w : Contacts.Path} {D : Finset Seed} {d rad : ℕ} {M : ℚ}

/-- An exit in either short prefix cannot be followed by a direct demand
through site eight. No slot multiplier is needed on these exits. -/
theorem Release.noShortDemand (u : Release w D d rad M) {x : Seed} (hx : x ∈ D)
    {t : ℕ} (ht : d ≤ t) (endAt : t ≤ 8) : ¬ Reentry.Demand (play x) w t := by
  intro e
  have h := u.demandGap hx e ht
  unfold releaseGap at h
  split at h <;> omega

theorem Release.noShortMarker (u : Release w D d rad M) {x : Seed} (hx : x ∈ D)
    {i j : ℕ} {z : ℤ} (hi : d ≤ i) (endAt : i+1+j ≤ 8) :
    ¬ markAt (play x) w i j z := by
  intro e
  have h := u.markGap hx hi e
  unfold releaseGap at h
  split at h <;> omega

#print axioms Release.noShortDemand
#print axioms Release.noShortMarker
end Coins
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
