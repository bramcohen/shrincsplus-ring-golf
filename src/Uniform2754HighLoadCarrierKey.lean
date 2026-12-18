import Uniform2754ChainRepairSlotInt
import Uniform2754ChainRepairTerminal
import Uniform2754ChainRepairPhysicalChoices
import Uniform2754ChainRepairPulse
import Uniform2754ChainRepairCarried
/-
  The two `key` lemmas for `fits_of_event` (Uniform2754HighLoadCarrierFits.lean §9).

  Fits' `key` hypothesis, for the encode round (`A := play ∘ seedsOf B b vs`,
  `W := goal B (turnTape xt)`):
    ∀ T, Plan.pinned36 k xt b T → ∀ j,
      (j ∈ central A W 36 T ↔ live (A j) W 36 = true)

  (a) `live_iff` / `live36`: PROVED, no hypotheses.
      `live a w s := (Reentry.slot a w s 0).central` (PhysicalChoices:17) and
      `Reentry.slot a w s n := Reentry.event a w (s+n)`, with
      `Reentry.sameCenter a w s n : (slot a w s n).central = true ↔ a.site (s+n) = w.site (s+n)`
      (Alias29ContactsRun:43-45).  NOTE: the `slot` behind `live` is `Reentry.slot`
      (ContactsRun), NOT `Coins.Integers.slot` (ChainRepairSlotInt:41, a fee table
      `ℕ → Fin 4 → ℕ → ℕ → ℕ → ℕ`); SlotInt is imported as requested but not used.

  (b) Equality "`Plan.selected36` = the date-36 site-matching set" is NOT what holds and NOT
      what `key` needs.  `selected36 i := awake36 ∨ (i is a row key) ∨ (∃ d, f d = i)`
      (ChainRepairTerminal:32); the row keys and the terminal suppliers `f d` carry no
      date-36 site condition, and `awake36` (a non-silent event at some date 36..43) is
      itself broader than a date-36 site match.  So `T` may strictly contain the matchers.
      The correct (weaker) form is the INCLUSION, which is all `key` uses:
        `matchers_sub`: carrier site match at 36  ⇒  j ∈ T,  for every `T` with `pinned36`.
      PROVED from the date-36 alignment of the lane and of the goal (`al`, `ag` below):
      carrier match ⇒ `(slot C W 36 0).central` (sameCenter) ⇒ the physical event at 36 is
      central (`Coins.copies.event`, Pulse:20) ⇒ it is not `.silent` ⇒ `awake36` at `d = 0`
      ⇒ `selected36` ⇒ `j ∈ T`.

  `key_of`: Fits' `key` from (a) and `matchers_sub`.  The direction `∈ central → live` is
  (a) alone; `live → ∈ central` is (a) plus `matchers_sub`.

  NAMED HYPOTHESES (the only ones):
    `hB : B ≤ 36`;
    `al : ∀ j, copies (Event.path k (b j)) (A j) z B 36`  (each lane aligned at date 36);
    `ag : copies (Event.path k x) W z B 36`               (the goal aligned at date 36).
  Reason: these are Fits §5 `lane_copies` (at t = 36, using `B + lag ≤ 36` from `fc_land`,
  `contact` from `cf`, `ca` from `exposes_turn`) and `goal_copies` (at t = 36, `ta` from
  `exposes_turn`), with `z = (Event.path k xt).site B`.  They live in Fits, whose closure
  (CarrierBridge → ChainRepairRow) is not built on the x86 host, so this file does not
  import Fits and states `key_of` over arbitrary carrier paths `A`, `W`; instantiating
  `A := play ∘ seedsOf B b vs`, `W := goal B (turnTape xt)` gives Fits' `key` verbatim
  (`(play ∘ seedsOf …) j` is `play (seedsOf … j)` by definition).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace CarrierKey

/-- (a) `live` is site equality at the date (any date). -/
theorem live_iff (a w : Contacts.Path) (s : ℕ) :
    Coins.Account.live a w s = true ↔ a.site s = w.site s := by
  unfold Coins.Account.live
  exact Reentry.sameCenter a w s 0

/-- (a) in the exact shape of Fits' `key` (date 36). -/
theorem live36 (a w : Contacts.Path) :
    Coins.Account.live a w 36 = true ↔ a.site 36 = w.site 36 :=
  live_iff a w 36

/-- A central physical event at date 36 makes the lane `awake36` (with `d = 0`). -/
theorem awake_of_central {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {j : Fin n}
    (h : (Reentry.event (Event.path k (b j)) (Event.path k x) 36).central = true) :
    Plan.awake36 k x b j := by
  refine ⟨0, fun e => ?_⟩
  have e' : Reentry.event (Event.path k (b j)) (Event.path k x) 36 = .silent := e
  rw [e'] at h
  exact absurd h (by decide)

/-- A carrier lane at the carrier goal's site at date 36 is `selected36`, for every rows `l`
and supplier choice `f`, given the date-36 alignment of the lane and the goal. -/
theorem selected_of_match {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {j : Fin n}
    {B : ℕ} {z : Site} {C W : Contacts.Path} (hB : B ≤ 36)
    (al : Coins.copies (Event.path k (b j)) C z B 36)
    (ag : Coins.copies (Event.path k x) W z B 36)
    (h : C.site 36 = W.site 36) :
    ∀ l f, Plan.selected36 k x b l f j := by
  intro l f
  have c : (Reentry.slot C W 36 0).central = true := (Reentry.sameCenter C W 36 0).mpr h
  have e : Reentry.event C W 36 = Reentry.event (Event.path k (b j)) (Event.path k x) 36 :=
    Coins.copies.event hB al ag
  have c' : (Reentry.event (Event.path k (b j)) (Event.path k x) 36).central = true := by
    rw [← e]; exact c
  exact Or.inl (awake_of_central c')

/-- (b), the form `key` needs: every date-36 carrier match lies in every pinned team `T`. -/
theorem matchers_sub {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {B : ℕ} {z : Site}
    (A : Fin n → Contacts.Path) (W : Contacts.Path) (hB : B ≤ 36)
    (al : ∀ j, Coins.copies (Event.path k (b j)) (A j) z B 36)
    (ag : Coins.copies (Event.path k x) W z B 36) :
    ∀ T, Plan.pinned36 k x b T → ∀ j, (A j).site 36 = W.site 36 → j ∈ T := by
  intro T hT j h
  obtain ⟨l, f, -, -, rfl⟩ := hT
  exact mem_filter.mpr ⟨mem_univ _, selected_of_match hB (al j) ag h l f⟩

/-- **`key_of`**: Fits' `key` hypothesis from (a) `live_iff` and (b) `matchers_sub`. -/
theorem key_of {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {B : ℕ} {z : Site}
    (A : Fin n → Contacts.Path) (W : Contacts.Path) (hB : B ≤ 36)
    (al : ∀ j, Coins.copies (Event.path k (b j)) (A j) z B 36)
    (ag : Coins.copies (Event.path k x) W z B 36) :
    ∀ T, Plan.pinned36 k x b T → ∀ j,
      (j ∈ Coins.central A W 36 T ↔ Coins.Account.live (A j) W 36 = true) := by
  intro T hT j
  rw [live_iff]
  unfold Coins.central
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨matchers_sub A W hB al ag T hT j h, h⟩⟩

#print axioms live_iff
#print axioms live36
#print axioms awake_of_central
#print axioms selected_of_match
#print axioms matchers_sub
#print axioms key_of

end CarrierKey
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
