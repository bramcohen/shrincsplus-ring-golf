import Uniform2752SweepDirected
import Uniform2752LargeFirstNamedPool
import Uniform2752LargeFirstPositionCap
import Uniform2752LargeFirstRouteCap
import Uniform2752LargeFirstTargetColumn
import Uniform2752LargeFirstShiftCost
import Uniform2752LargeFirstDirect
import Uniform2752LargeFirstPayments
import Uniform2752LargeFirstMaskAverage
import Uniform2752LargeFirstRouteHorizon
import Uniform2752LargeFirstRequests

/-!
# Chronological transport for Heavy `3.1.2` (`sweepRetained`)

Specializes `FirstCover.Tariff.named_pool` and `UnionLaw.price_from_positions` to
`j = 44`, `c = Change.normal`, `labels = fun _ => none`, and zero flag state,
reducing the physical sweep cap `cap` of `SweepDirected.sweep_of_directed_check`
to the per-history donor budget on `Fin q → Tape45 (Event.width k)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransport
open Finset Contacts Paths Batch MiddleBand SweepMatrix SweepDirected
open FirstCover FirstCover.Tariff FirstCover.Rank FirstCover.Rank.Packed
open FirstCover.UnionLaw FirstCover.Refresh FirstCover.Ordering
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Embed a sweep `(h, y)` into `FirstCover.Timeline` with zero activity flags. -/
def sweepTimeline (h : History) (y : ArrivalProfile) : FirstCover.Timeline where
  state b :=
    if hz : b.val = 0 then (⟨h.1.val, by omega⟩, 0)
    else (⟨(h.2 ⟨b.val - 1, by omega⟩).1.val, by omega⟩, 0)
  arrivals := y

theorem sweepTimeline_state_zero (h : History) (y : ArrivalProfile) :
    (sweepTimeline h y).state 0 = (⟨h.1.val, by omega⟩, 0) := by
  simp [sweepTimeline]

theorem sweepTimeline_state_castSucc (h : History) (y : ArrivalProfile) (z : Fin 11) :
    ((sweepTimeline h y).state z.castSucc).1.val = (previousCount h z).val ∧
    ((sweepTimeline h y).state z.castSucc).2 = 0 := by
  unfold sweepTimeline previousCount
  by_cases hz : z.val = 0
  · simp [hz]
  · simp [hz]

theorem sweepTimeline_state_succ (h : History) (y : ArrivalProfile) (z : Fin 11) :
    ((sweepTimeline h y).state z.succ).1.val = (h.2 z).1.val ∧
    ((sweepTimeline h y).state z.succ).2 = 0 := by
  simp [sweepTimeline]

theorem sweepTimeline_state_last (h : History) (y : ArrivalProfile) :
    ((sweepTimeline h y).state (Fin.last 11)).1.val = (h.2 10).1.val ∧
    ((sweepTimeline h y).state (Fin.last 11)).2 = 0 := by
  simp [sweepTimeline]

/-- Package `SweepParams` into a `FirstCover.Tariff` (`normal = 1`, `free = force = 0`, `price 44 = 2^88`). -/
def sweepTariff (sp : SweepParams) : FirstCover.Tariff where
  arrive _ s := 32 * sp.pAt ⟨(s / 4) % 11, Nat.mod_lt _ (by decide)⟩
  price s := if s = 44 then 2^88 else sp.rho.getD s 0
  guard _ := sp.guard
  front i := if i = 0 then 2^224 else 0

theorem sweepTariff_price_44 (sp : SweepParams) (k : Fin 3) :
    ((sweepTariff sp).rates k).price 44 = 1 := by
  simp [Tariff.rates, sweepTariff]

theorem sweepTariff_blockPrice (sp : SweepParams) (z : Fin 11) (f : Fin 8) :
    (sweepTariff sp).blockPrice z f = sp.pAt z := by
  unfold Tariff.blockPrice sweepTariff
  have hslot : ∀ a : Fin 4, ((Front.slot z a) / 4) % 11 = z.val := by
    intro a
    unfold Front.slot
    have hz := z.isLt
    have ha := a.isLt
    omega
  have hsup : (univ.sup fun a : Fin 4 =>
      32 * sp.pAt ⟨(Front.slot z a / 4) % 11, Nat.mod_lt _ (by decide)⟩) = 32 * sp.pAt z := by
    apply le_antisymm
    · refine Finset.sup_le fun a _ => ?_
      have heq : (⟨(Front.slot z a / 4) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = z :=
        Fin.ext (hslot a)
      rw [heq]
    · have := Finset.le_sup (s := (univ : Finset (Fin 4)))
        (f := fun a : Fin 4 => 32 * sp.pAt ⟨(Front.slot z a / 4) % 11, Nat.mod_lt _ (by decide)⟩)
        (mem_univ 0)
      have heq : (⟨(Front.slot z 0 / 4) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = z :=
        Fin.ext (hslot 0)
      rwa [heq] at this
  rw [hsup]
  omega

theorem sweepTariff_initial_normal (sp : SweepParams) :
    (sweepTariff sp).initial.normal = 1 := by
  simp [Tariff.initial, Front.normal, sweepTariff]

theorem sweepTariff_terminalRate (sp : SweepParams) (t : FirstCover.Timeline) :
    (sweepTariff sp).terminalRate t = sp.guard := by
  simp [Tariff.terminalRate, sweepTariff]

/-- At `j = 44`, `Slots.pass 44 z D` holds unconditionally for zero-flag states. -/
theorem sweepTimeline_pass (h : History) (y : ArrivalProfile) (z : Fin 11) (D : FirstCover.Miss) :
    Slots.pass 44 z D ((sweepTimeline h y).state z.castSucc) ((sweepTimeline h y).state z.succ) := by
  have h1 := (sweepTimeline_state_castSucc h y z).2
  have h2 := (sweepTimeline_state_succ h y z).2
  unfold Slots.pass
  constructor
  · intro a ha
    have hz := z.isLt; have ha' := a.isLt; omega
  · have hno : ¬ ∃ a ∈ D, 44 < 4 * z.val + a.val ∧ 4 * z.val + a.val ≤ 35 := by
      rintro ⟨a, _, hlo, hhi⟩; omega
    simp [h1, h2, hno]

/-- Each `FirstCover.Tariff.entry` at `j = 44, none, none` is bounded by `sweepEntry`. -/
theorem sweepTariff_entry_le (k : Fin 3) (sp : SweepParams)
    (h : History) (y : ArrivalProfile) (dirs : Tariff.Directions) (z : Fin 11) :
    (sweepTariff sp).entry k 44 (sweepTimeline h y) dirs z none none ≤
      sweepEntry k z (sp.pAt z) (sp.rhoAt z) (previousCount h z) (h.2 z).1 (y z) := by
  let p := sweepTariff sp
  let t := sweepTimeline h y
  let i := t.state z.castSucc
  let f := t.state z.succ
  let s := (p.rates k).slots p.initial 44 z
  have hreal : Rank.realized (Rank.alphabet z) s.law := p.realized k z
  unfold Tariff.entry
  dsimp only
  rw [Rank.direct_eq]
  refine (Rank.bill_le hreal none i f (y z) (s.toll 44 z i f none) (s.toll0 44 z i f none)).trans ?_
  unfold Law.pay
  split_ifs with hfeas
  · have hi := (sweepTimeline_state_castSucc h y z).1
    have hf := (sweepTimeline_state_succ h y z).1
    have hbp : s.law.price i.2 = sp.pAt z := by
      change p.blockPrice z i.2 = sp.pAt z
      exact sweepTariff_blockPrice sp z i.2
    have hdesc : ((s.law.price i.2 - i.1.val).descFactorial (y z).val : ℚ) ≤
        ((sp.pAt z ^ (y z).val : ℕ) : ℚ) := by
      rw [hbp]
      have h1 : (sp.pAt z - i.1.val).descFactorial (y z).val ≤ (sp.pAt z - i.1.val) ^ (y z).val :=
        Nat.descFactorial_le_pow _ _
      have h2 : (sp.pAt z - i.1.val) ^ (y z).val ≤ sp.pAt z ^ (y z).val :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) _
      exact_mod_cast h1.trans h2
    unfold sweepEntry
    dsimp only
    rw [div_eq_mul_inv, mul_comm _ (_⁻¹), ← mul_assoc, mul_comm (_⁻¹), mul_assoc,
      mul_sum, mul_sum]
    refine sum_le_sum fun R _ => ?_
    have hpass : Slots.pass 44 z R i f := sweepTimeline_pass h y z R
    have htoll : s.toll 44 z i f none R =
        ∏ a : Fin 4, if a ∈ R then (sp.rhoAt z a : ℚ) / 2^88 else 1 := by
      simp only [Slots.toll, if_pos hpass, Option.elim, Slots.weight, prod_ite_mem, univ_inter]
      refine prod_congr rfl fun a _ => ?_
      have hne : 4 * z.val + a.val ≠ 44 := by have := z.isLt; have := a.isLt; omega
      simp [s, p, Tariff.rates, sweepTariff, SweepParams.rhoAt, hne]
    rw [htoll]
    have hcnt : s.law.count none i.1 f.1 (y z).val R =
        FirstCover.Rank.Packed.count z (Tariff.support k z) none
          ⟨(previousCount h z).val, by omega⟩ ⟨(h.2 z).1.val, by omega⟩ (y z).val R := by
      have hi_eq : i.1 = ⟨(previousCount h z).val, by omega⟩ := Fin.ext hi
      have hf_eq : f.1 = ⟨(h.2 z).1.val, by omega⟩ := Fin.ext hf
      rw [hi_eq, hf_eq]
      exact (count_table z (Tariff.support k z) (p.blockPrice z) none _ _ (y z).val).symm ▸ rfl
    have hden : s.law.words = Paths.radix z.val := by
      change ((Rank.alphabet z).map Rank.Letter.mult).sum = Paths.radix z.val
      exact Rank.alphabet_size z
    have hden_eq : Rank.denominator s.law.words i.1.val (y z).val none =
        Rank.denominator (Paths.radix z.val) (previousCount h z).val (y z).val none := by
      rw [hden, hi]
    simp only [must, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hcnt ⊢
    rw [hcnt, hden_eq, ← div_eq_mul_inv]
    have hnonneg : 0 ≤ ((FirstCover.Rank.Packed.count z (Tariff.support k z) none
        ⟨(previousCount h z).val, by omega⟩ ⟨(h.2 z).1.val, by omega⟩ (y z).val R : ℕ) : ℚ) *
        (∏ a : Fin 4, if a ∈ R then (sp.rhoAt z a : ℚ) / 2^88 else 1) /
        (Rank.denominator (Paths.radix z.val) (previousCount h z).val (y z).val none : ℚ) := by
      apply div_nonneg (mul_nonneg (by positivity) (prod_nonneg fun a _ => by split_ifs <;> positivity))
      positivity
    calc
      ((s.law.price i.2 - i.1.val).descFactorial (y z).val : ℚ) *
          (((FirstCover.Rank.Packed.count z (Tariff.support k z) none
            ⟨(previousCount h z).val, by omega⟩ ⟨(h.2 z).1.val, by omega⟩ (y z).val R : ℕ) : ℚ) /
            (Rank.denominator (Paths.radix z.val) (previousCount h z).val (y z).val none : ℚ)) *
          (∏ a : Fin 4, if a ∈ R then (sp.rhoAt z a : ℚ) / 2^88 else 1)
        = ((s.law.price i.2 - i.1.val).descFactorial (y z).val : ℚ) *
          (((FirstCover.Rank.Packed.count z (Tariff.support k z) none
            ⟨(previousCount h z).val, by omega⟩ ⟨(h.2 z).1.val, by omega⟩ (y z).val R : ℕ) : ℚ) *
            (∏ a : Fin 4, if a ∈ R then (sp.rhoAt z a : ℚ) / 2^88 else 1) /
            (Rank.denominator (Paths.radix z.val) (previousCount h z).val (y z).val none : ℚ)) := by
            ring
      _ ≤ ((sp.pAt z ^ (y z).val : ℕ) : ℚ) * _ :=
          mul_le_mul_of_nonneg_right hdesc hnonneg
      _ = _ := by ring
  · simp only [zero_mul, sum_const_zero]
    exact sweepEntry_nonneg k z (sp.pAt z) (sp.rhoAt z) (previousCount h z) (h.2 z).1 (y z)

/-- Pure tape regularity condition for a given miss mask `M : Fin 11 → Miss`:
every missed turn `4*z + i` (`i ∈ M z`) is covered by `offCenter ∨ Contacts.Joined`. -/
def sweepJoined {q : ℕ} (p : Tapes (Fin q)) (w : Path) (M : Fin 11 → Miss) : Prop :=
  ∀ z : Fin 11, ∀ i ∈ M z,
    let s := 4 * z.val + i.val
    FirstCover.Refresh.offCenter p w s ∨ Contacts.Joined p (45 - s) (s + 1) (Contacts.Sibling w s)

/-- `Event.regular` implies `sweepJoined` at `rawMask (unpaid k a r)`. -/
theorem sweep_regular_joined {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    (hreg : Event.regular k a r) :
    sweepJoined (Event.tapes k a) (Event.path k r) (Rank.rawMask (Rank.unpaid k a r)) := by
  intro z i hi
  have hs : 4 * z.val + i.val < 44 := by have := z.isLt; have := i.isLt; omega
  have hv := hreg.1 (4 * z.val + i.val) hs
  unfold Event.valid Contacts.Valid at hv
  rcases hv with hjoin | hgood
  · exact Or.inr hjoin
  · left
    have hunp : Rank.unpaid k a r (4 * z.val + i.val) := by
      simpa [Rank.rawMask] using hi
    exact FirstCover.unpaid_parent hunp (Or.inr hgood)

/-- Physical sweep encoding agrees with `Refresh.tapeCounts` and `occupiedBy`. -/
theorem sweep_counts_of_encode {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    (h : History) (y : ArrivalProfile)
    (hall : MiddleBand.sweepAllowed (MiddleBand.physical k q) a r)
    (henc : encode k a r = h) (harr : arrivalCode k a r = y) :
    Refresh.tapeCounts (Event.tapes k a) (Event.path k r) (sweepTimeline h y) ∧
    (Refresh.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a).card = h.1.val := by
  obtain ⟨hstart, hafter, _, _⟩ := encode_exact k a r hall
  rw [henc] at hstart hafter
  constructor
  · intro z
    have h1 := (sweepTimeline_state_castSucc h y z).1
    have h2 := (sweepTimeline_state_succ h y z).1
    have hsame : ∀ j : ℕ, Refresh.sameSite (Event.tapes k a) (Event.path k r) z j =
        SweepMatrix.active k a r z j := by
      intro j
      ext l
      simp [Refresh.sameSite, SweepMatrix.active, Contacts.centralLabels, Event.tapes]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, hsame 0, ← SweepMatrix.incoming_eq]
      unfold previousCount SweepMatrix.incoming
      by_cases hz : z.val = 0
      · simp [hz, hstart]
      · simp only [dif_neg hz]
        have := hafter ⟨z.val - 1, by omega⟩
        exact this
    · rw [h2, hsame 4, ← SweepMatrix.following_eq]
      exact hafter z
    · rw [← harr]
      change (arrivalCode k a r z).val = (freshSet (Refresh.sameSite (Event.tapes k a) (Event.path k r) z)).card
      have hm : (arrivalCode k a r z).val = arrivals11 (MiddleBand.physical k q) a r z :=
        Nat.mod_eq_of_lt (arrivals_limit hall z)
      rw [hm, SweepMatrix.arrivals11_eq]
      congr 1
      ext l
      simp only [freshSet, mem_biUnion, mem_range, mem_sdiff, hsame]
  · rw [Refresh.owner_zero]
    exact hstart.symm

end
#print axioms sweepTimeline_pass
#print axioms sweepTariff_entry_le
#print axioms sweep_counts_of_encode
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransport
