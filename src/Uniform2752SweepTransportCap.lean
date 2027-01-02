import Uniform2752SweepTransport
import Uniform2752SweepWaveBooks
import Uniform2752InteriorBandOccupied
import Uniform2752LargeFirstTree
import Uniform2752LargeFirstPaidBill

/-!
# Chronological transport reduction for `SweepCapAll` (`3.1.2.1`)

Reduces the physical sweep probability on `(Event.regular ∧ atPeak ∧ encode = h ∧ arrivalCode = y)`
via `Start.subset_bound`, `Start.fiber_average`, `Refresh.swap_average` (on `rerank`),
a retained-tip-preserving `Columns.compare` transfer (`capped_transfer_sweep`),
`UnionLaw.pool_target`, and `UnionLaw.price_from_positions` to a single `positionMass` bound
on `Fin q → Tape45 (Event.width k)` (`sweep_profile_of_positions`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransportCap
open Finset Contacts Paths Batch MiddleBand SweepMatrix SweepDirected SweepTransport
open FirstCover FirstCover.Start FirstCover.Tariff FirstCover.UnionLaw FirstCover.Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Observable 45-turn tape coverage condition for a given miss mask `M : Fin 11 → Miss`:
for every missed turn `s = 4*z + i`:
- either `siteD w s` at turn `s`, or `siteO w s` at turn `s + 1` is occupied;
- or for `s < 36`, the `Wave.coverage` threshold holds on `Sieve.Later.Grid.occupied` (depends only on turns `≤ 44`);
- or for `36 ≤ s < 44`, some branch `A ∈ Refresh.complete w s` is fully occupied (turns `≤ 45`, with turn `45` only at `retainedTip`). -/
def sweepCovered45 {q : ℕ} (p : Tapes (Fin q)) (w : Path) (M : Fin 11 → FirstCover.Miss) : Prop :=
  ∀ z : Fin 11, ∀ i ∈ M z,
    let s := 4 * z.val + i.val
    Refresh.occupied p s (Donor.siteD w s) ∨
    Refresh.occupied p (s + 1) (Donor.siteO w s) ∨
    (if s < 36 then
      let f : Contacts.FrameOf := ⟨Contacts.Cover.outer w s, false⟩
      (Contacts.Wave.coverage q (Contacts.SweepWaveBooks.waveZ q)
        (Contacts.SweepWaveBooks.waveU q) (Contacts.SweepWaveBooks.waveD q)).getD s 0 ≤
        ((Contacts.Sieve.Later.Grid.occupied f p s).biUnion Contacts.Sieve.Later.Grid.segment).card
    else
      ∃ A ∈ Refresh.complete w s, ∀ u ∈ A, Refresh.found p w s u)

private theorem siteD_val_eq (w : Path) (s : ℕ) :
    (Contacts.Cover.siteD w s).val = Donor.siteD w s := by
  unfold Contacts.Cover.siteD Contacts.Cover.otherPar Donor.siteD
  rfl

private theorem siteO_val_eq (w : Path) (s : ℕ) :
    (Contacts.Cover.siteO w s).val = Donor.siteO w s := by
  unfold Contacts.Cover.siteO Contacts.Cover.otherPar
  exact Refresh.other_O w s

private theorem grid_occupied_congr {q : ℕ} {p p' : Tapes (Fin q)} (w : Path) (s : ℕ) (hs : s < 36)
    (hpos : ∀ l i, i ≤ 44 → p.pos l i = p'.pos l i) :
    Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ p s =
      Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ p' s := by
  ext k
  simp only [Contacts.Sieve.Later.Grid.occupied, mem_filter, mem_univ, true_and,
    Contacts.Sieve.Later.Grid.present, Contacts.FrameOf.marker]
  have hi44 : s + 2 + k.1.val ≤ 44 := by have := k.1.isLt; omega
  have heq : ∀ l : Fin q, p.pos l (s + 2 + k.1.val) = p'.pos l (s + 2 + k.1.val) :=
    fun l => hpos l _ hi44
  simp_rw [heq]

/-- `Event.regular` implies `sweepCovered45` at `rawMask (unpaid k a r)` for all `46 ≤ q ≤ 73`. -/
theorem sweep_regular_covered45 {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    (hlo : 46 ≤ q) (hhi : q ≤ 73) (hreg : Event.regular k a r) :
    sweepCovered45 (Event.tapes k a) (Event.path k r)
      (FirstCover.Rank.rawMask (FirstCover.Rank.unpaid k a r)) := by
  intro z i hi
  have hs44 : 4 * z.val + i.val < 44 := by have := z.isLt; have := i.isLt; omega
  by_cases hd : Refresh.occupied (Event.tapes k a) (4 * z.val + i.val)
      (Donor.siteD (Event.path k r) (4 * z.val + i.val))
  · exact Or.inl hd
  by_cases ho : Refresh.occupied (Event.tapes k a) (4 * z.val + i.val + 1)
      (Donor.siteO (Event.path k r) (4 * z.val + i.val))
  · exact Or.inr (Or.inl ho)
  refine Or.inr (Or.inr ?_)
  have hunp : FirstCover.Rank.unpaid k a r (4 * z.val + i.val) := by
    simpa [FirstCover.Rank.rawMask] using hi
  split_ifs with hs36
  · obtain ⟨hvz, hbook⟩ := Contacts.SweepWaveBooks.book_valid_q q hlo hhi
    have hnD : ¬ Contacts.Visited (Event.tapes k a) (4 * z.val + i.val)
        (Contacts.Cover.siteD (Event.path k r) (4 * z.val + i.val)) := by
      rintro ⟨l, hl⟩
      exact hd ⟨l, by rw [hl, siteD_val_eq]⟩
    have hnO : ¬ Contacts.Visited (Event.tapes k a) (4 * z.val + i.val + 1)
        (Contacts.Cover.siteO (Event.path k r) (4 * z.val + i.val)) := by
      rintro ⟨l, hl⟩
      exact ho ⟨l, by rw [hl, siteO_val_eq]⟩
    exact Contacts.Cover.occupied_coverage (Event.tapes k a) (Event.path k r)
      (Event.digits ∘ a) (Event.digits r) (4 * z.val + i.val) hs36
      (hreg.1 (4 * z.val + i.val) hs44) hunp hnD hnO
      ⟨Contacts.Cover.outer (Event.path k r) (4 * z.val + i.val), false⟩ rfl hvz hbook
  · have hj := sweep_regular_joined k a r hreg z i hi
    have hcenter : ∀ l : Fin q,
        (Event.tapes k a).pos l (4 * z.val + i.val) = (Event.path k r).site (4 * z.val + i.val) →
        (Event.tapes k a).dir l (4 * z.val + i.val) = (Event.path k r).dir (4 * z.val + i.val) := by
      intro l hpos
      by_contra hne
      exact hunp ⟨l, hpos, Or.inl hne⟩
    have hno : ¬ Refresh.offCenter (Event.tapes k a) (Event.path k r) (4 * z.val + i.val) := by
      rintro ⟨l, h, b, e⟩
      exact hd ⟨l, Donor.other_parent h e⟩
    have habs := Refresh.outer_absent (Refresh.prior_miss hcenter hd) ho
    have hjoined := hj.resolve_left hno
    rw [show 45 - (4 * z.val + i.val) = (44 - (4 * z.val + i.val)) + 1 by omega,
      Contacts.Joined] at hjoined
    have hjout : Contacts.Joined (Event.tapes k a) (44 - (4 * z.val + i.val))
        (4 * z.val + i.val + 2) (Refresh.outer (Event.path k r) (4 * z.val + i.val)) := by
      rcases hjoined (!((Event.path k r).dir (4 * z.val + i.val))) with hok | ⟨l, he⟩
      · exact hok
      · exact (habs l _ he).elim
    have hnout : ¬ Contacts.Visited (Event.tapes k a) (4 * z.val + i.val + 2)
        (Refresh.outer (Event.path k r) (4 * z.val + i.val)) := by
      rintro ⟨l, he⟩
      rw [(Event.tapes k a).follows] at he
      exact habs l _ he
    by_cases hs43 : 4 * z.val + i.val = 43
    · rw [hs43] at hjout hnout ⊢
      obtain ⟨x, hret, l, hl⟩ := Donor.last_marker (Event.tapes k a) (Event.path k r)
        (Refresh.outer (Event.path k r) 43) (Refresh.outer_val (Event.path k r) 43) hjout hnout
      refine ⟨{(0, (!((Event.path k r).dir 43)).toNat)}, ?_, ?_⟩
      · simp [Refresh.complete]
      · intro u hu
        rw [mem_singleton.mp hu]
        have hx : x = (!((Event.path k r).dir 43)).toNat := hret.2 rfl
        rw [hx] at hl
        exact ⟨l, hl⟩
    · unfold Refresh.complete
      rw [if_neg hs43]
      refine Refresh.tree_cover (Event.tapes k a) (Event.path k r) (4 * z.val + i.val)
        (44 - (4 * z.val + i.val)) 0 0 (Refresh.outer (Event.path k r) (4 * z.val + i.val))
        ?_ hjout hnout
      rw [Refresh.outer_val, pow_zero, mul_one, add_zero, Donor.outerChild, Nat.mod_mod]

/-- Transfer `sweepCovered45` from `p` to `p'` whenever `p` and `p'` agree at all turns `≤ 44`
and preserve every label hitting a `retainedTip` at turn `45`. -/
theorem sweepCovered45_mono {q : ℕ} {p p' : Tapes (Fin q)} (w : Path)
    (M : Fin 11 → FirstCover.Miss)
    (hpos44 : ∀ l i, i ≤ 44 → p'.pos l i = p.pos l i)
    (htip45 : ∀ (l : Fin q) (s i x : ℕ), 36 ≤ s → s + 2 + i = 45 →
      Donor.retainedTip (w.dir s) i x →
      (p.pos l 45).val = Donor.markerSite w s i x →
      (p'.pos l 45).val = Donor.markerSite w s i x)
    (hcov : sweepCovered45 p w M) :
    sweepCovered45 p' w M := by
  intro z i hi
  have hs44 : 4 * z.val + i.val < 44 := by have := z.isLt; have := i.isLt; omega
  rcases hcov z i hi with ⟨l, hl⟩ | ⟨l, hl⟩ | hrest
  · exact Or.inl ⟨l, by rw [hpos44 l _ (by omega), hl]⟩
  · exact Or.inr (Or.inl ⟨l, by rw [hpos44 l _ (by omega), hl]⟩)
  · refine Or.inr (Or.inr ?_)
    split_ifs at hrest ⊢ with hs36
    · rw [grid_occupied_congr w _ hs36 hpos44]
      exact hrest
    · obtain ⟨A, hA, hfound⟩ := hrest
      refine ⟨A, hA, fun u hu => ?_⟩
      obtain ⟨l, hl⟩ := hfound u hu
      have hins := Refresh.complete_inside hA hu
      by_cases h45 : 4 * z.val + i.val + 2 + u.1 = 45
      · rw [Refresh.found, h45]
        exact ⟨l, htip45 l (4 * z.val + i.val) u.1 u.2 (by omega) h45 (hins.2.2 h45) (by rwa [h45] at hl)⟩
      · exact ⟨l, by rw [hpos44 l _ (by omega), hl]⟩

/-- Any label `l` with `tested C g l = true` cannot hit a `retainedTip` at turn `45`. -/
private theorem tested_cannot_hit_tip {q n : ℕ} {a : Bucket q} {k : Fin 3} {r : Ticket}
    {C : Finset (Fin q)} {g : Fin n → Fin q}
    (hC : C = Witness.home (Event.terminal k ∘ a) (Event.terminal k r))
    (hcov : Witness.covers (fun l => Contacts.Masks.supplies (Event.terminal k (a l)) (Event.terminal k r)) C g)
    (l : Fin q) (htest : Witness.tested C g l = true)
    (s i x : ℕ) (hs36 : 36 ≤ s) (h45 : s + 2 + i = 45)
    (hret : Donor.retainedTip ((Event.path k r).dir s) i x) :
    ((Event.path k (a l)).site 45).val ≠ Donor.markerSite (Event.path k r) s i x := by
  subst hC
  intro heq
  have hreg := Witness.tested_region hcov l htest
  have hoff : ∃ g0, (g0 = 0 ∨ Donor.guardOffset g0) ∧
      ((Event.path k (a l)).site 44).val ≡ ((Event.path k r).site 44).val + g0 [MOD 2049] := by
    rcases hreg with h0 | hmem
    · refine ⟨0, Or.inl rfl, ?_⟩
      change ((Event.path k (a l)).site 44).val = ((Event.path k r).site 44).val at h0
      rw [h0, Nat.add_zero]
    · obtain ⟨g0, hg0, hmod⟩ := Donor.region_offset hmem
      exact ⟨g0, Or.inr hg0, hmod⟩
  obtain ⟨g0, hg0, hmod⟩ := hoff
  apply Donor.protected_tip_miss (Event.path k r) (a := s) (i := i) (x := x)
    (src := ((Event.path k (a l)).site 44).val) (g := g0) (by omega) hs36 hret hg0 hmod
  refine ⟨fun _ => (Event.path k (a l)).dir 44, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold Donor.endpoint Donor.encode
  have hstep : ((Event.path k (a l)).site 45).val =
      (2 * ((Event.path k (a l)).site 44).val + ((Event.path k (a l)).dir 44).toNat) % 2049 := by
    rw [(Event.path k (a l)).follows]; rfl
  have heq' : ((Event.path k (a l)).site 45).val % 2049 = Donor.markerSite (Event.path k r) s i x % 2049 :=
    congrArg (· % 2049) heq
  rw [hstep, Nat.mod_mod] at heq'
  simpa [mul_comm, Finset.sum_const, Finset.card_univ] using heq'

/-- Twin of `Refresh.capped_transfer` (with `A = ∅`) that additionally passes the retained-tip
turn-45 preservation property to `bound`, allowing `sweepCovered45` to transfer cleanly to `Tape45`. -/
theorem capped_transfer_sweep {q : ℕ} (k : Fin 3) (r : Ticket)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (left : ∀ a, 0 ≤ F a) (right : ∀ v, 0 ≤ G v)
    (bound : ∀ (a : Bucket q) (v : Fin q → Tape45 (Event.width k)),
      (∀ l, (v l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k v l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k v l).dir i = (Event.path k (a l)).dir i) →
      (∀ (l : Fin q) (s i x : ℕ), 36 ≤ s → s + 2 + i = 45 →
        Donor.retainedTip ((Event.path k r).dir s) i x →
        ((Event.path k (a l)).site 45).val = Donor.markerSite (Event.path k r) s i x →
        ((paths45 k v l).site 45).val = Donor.markerSite (Event.path k r) s i x) →
      F a ≤ G v) :
    avg (fun a => if Guard (Event.terminal k ∘ a) (Event.terminal k r) then F a else 0) ≤
      UnionLaw.cappedBill (Refresh.finalSites k) ((Event.path k r).site 44) G := by
  let f0 : (∅ : Finset (ℕ × ℕ)) → Fin q := fun u => (Finset.notMem_empty _ u.property).elim
  have hreal : ∀ a : Bucket q, Contacts.realizes (Event.tapes k a) ∅ f0 :=
    fun _ u => (Finset.notMem_empty _ u.property).elim
  -- `UnionLaw.cappedBill` is `min (avg G) (UnionLaw.columnBill ... G)`, and `cappedQuote k r ∅ f0 G`
  -- bounds `avg` by `min (avg G) (guardQuote k r ∅ f0 G)`, while `UnionLaw.columnBill = guardQuote` via `Refresh.capped_transfer`?
  -- Wait: use `le_min` directly, exactly as in `Refresh.capped_transfer` + `Refresh.split_guard` + `Refresh.split_term`!
  refine le_min ?_ ?_
  · -- Branch 1: `≤ avg G` via `Columns.compare k (fun _ => false)` (horizon = 45 for every `l`)
    letI : Nonempty Column := ⟨(Columns.unpack k false (r, false)).2.1⟩
    have eq : avg (fun v : Fin q → Tape45 (Event.width k) => avg (fun _ : Fin q → Column => G v)) = avg G :=
      congrArg avg (funext fun v => Refresh.fixed_column (X := Fin q → Column) (G v))
    refine le_trans ?_ eq.le
    refine Columns.compare k (fun _ => false) _ (fun v _ => G v) ?_
    intro a v _ own pos dir _
    split_ifs with hg
    · exact bound a v own
        (fun l i hi => pos l i (hi.trans (by decide)))
        (fun l i hi => dir l i (lt_of_lt_of_le hi (by decide)))
        (fun l s i x _ _ _ hhit => by rw [pos l 45 (by decide), hhit])
    · exact right v
  · -- Branch 2: `≤ UnionLaw.columnBill (Refresh.finalSites k) ((Event.path k r).site 44) G`
    -- Notice `UnionLaw.columnBill (Refresh.finalSites k) ((Event.path k r).site 44) G` equals
    -- `guardQuote k r ∅ f0 G` (exact definition from `Uniform2752LargeFirstTargetColumn.lean`!).
    have hsplit : avg (fun a => if Guard (Event.terminal k ∘ a) (Event.terminal k r) then F a else 0) ≤
        guardQuote k r ∅ f0 G := by
      unfold guardQuote
      refine witness_average (q := q) _ (fun _ g a =>
        if Witness.covers (fun l => Contacts.Masks.supplies (Event.terminal k (a l)) (Event.terminal k r))
            (Witness.home (Event.terminal k ∘ a) (Event.terminal k r)) g then F a else 0) _ ?_ ?_
      · intro a
        have hgr := guard_realizes (Event.terminal k ∘ a) (Event.terminal k r) True (F a) (left a)
        simpa using hgr
      · intro n g
        refine grouped_avg (fun a : Bucket q => Witness.home (Event.terminal k ∘ a) (Event.terminal k r))
          (fun v c => Witness.home (columns45 k v c) (Event.terminal k r)) _ _ ?_
        intro C
        simp only [home_filter]
        refine Columns.compare k (Witness.tested C g) _ _ ?_
        intro a v c own pos dir ends
        by_cases ok : Witness.home (Event.terminal k ∘ a) (Event.terminal k r) = C ∧
            Witness.covers (fun l => Contacts.Masks.supplies (Event.terminal k (a l)) (Event.terminal k r)) C g
        · have ok' : assignmentTest (Event.tapes k a) (Event.terminal k ∘ a) (Event.terminal k r) ∅ f0 C g :=
            ⟨hreal a, ok.1, ok.2⟩
          have tr := assignment_transfer (p := Event.tapes k a) (a := Event.terminal k ∘ a)
            (w := Event.path k r) (a' := columns45 k v c) (b := Event.terminal k r)
            (fun _ hu => (Finset.notMem_empty _ hu).elim) (fun _ => rfl) rfl (paths45 k v) pos ends (fun _ => rfl) ok'
          have htr : (∀ u : (∅ : Finset (ℕ × ℕ)), ((paths45 k v (f0 u)).site u.val.1).val = u.val.2) ∧
              Witness.home (columns45 k v c) (Event.terminal k r) = C ∧
              Witness.covers (fun l => Contacts.Masks.supplies (columns45 k v c l) (Event.terminal k r)) C g := tr
          rw [if_pos ok, if_pos ⟨htr.1, htr.2.1, htr.2.2⟩]
          have lo (l : Fin q) : 44 ≤ Columns.horizon (Witness.tested C g l) := by
            unfold Columns.horizon; split <;> decide
          refine bound a v own
            (fun l i hi => pos l i (hi.trans (lo l)))
            (fun l i hi => dir l i (lt_of_lt_of_le hi (lo l))) ?_
          intro l s i x hs36 h45 hret hhit
          cases htest : Witness.tested C g l
          · have h45' : 45 ≤ Columns.horizon (Witness.tested C g l) := by
              rw [htest]; decide
            rw [pos l 45 h45', hhit]
          · exact absurd hhit (tested_cannot_hit_tip ok.1.symm ok.2 l htest s i x hs36 h45 hret)
        · rw [if_neg ok]
          split_ifs
          · exact right v
          · exact le_rfl
    exact hsplit.trans (le_of_eq (by
      -- `guardQuote k r ∅ f0 G = UnionLaw.columnBill (Refresh.finalSites k) ((Event.path k r).site 44) G`
      unfold guardQuote UnionLaw.columnBill Refresh.finalSites
      refine sum_congr rfl fun n _ => congrArg (· / _) (sum_congr rfl fun g _ => ?_)
      refine congrArg avg (funext fun v => congrArg avg (funext fun c => ?_))
      have hempty : ∀ u : (∅ : Finset (ℕ × ℕ)), ((paths45 k v (f0 u)).site u.val.1).val = u.val.2 :=
        fun u => (Finset.notMem_empty _ u.property).elim
      simp [hempty, columns45, paths45]))

/-- Pure 45-turn tape weight for fixed `(k, q, t, S, r, M)`. -/
def sweepTapeWeight {q : ℕ} (k : Fin 3) (t : FirstCover.Timeline)
    (S : Finset (Fin q)) (r : Ticket) (M : Fin 11 → FirstCover.Miss)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  if InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
      Refresh.tapeCounts (bundle45 k v) (Event.path k r) t ∧
      sweepCovered45 (bundle45 k v) (Event.path k r) M then
    Refresh.maskRate (bundle45 k v) (Event.path k r) M
  else 0

theorem sweepTapeWeight_nonneg {q : ℕ} (k : Fin 3) (t : FirstCover.Timeline)
    (S : Finset (Fin q)) (r : Ticket) (M : Fin 11 → FirstCover.Miss)
    (v : Fin q → Tape45 (Event.width k)) :
    0 ≤ sweepTapeWeight k t S r M v := by
  unfold sweepTapeWeight
  split_ifs
  · exact Refresh.maskRate_nonneg _ _ _
  · exact le_rfl

/-- Sum over all miss masks `M : Fin 11 → Miss` of `sweepTapeWeight`. -/
def sweepTrialMass {q : ℕ} (k : Fin 3) (t : FirstCover.Timeline)
    (S : Finset (Fin q)) (z : Trial k q) : ℚ :=
  ∑ M : Fin 11 → FirstCover.Miss, sweepTapeWeight k t S z.1 M z.2

theorem sweepTrialMass_nonneg {q : ℕ} (k : Fin 3) (t : FirstCover.Timeline)
    (S : Finset (Fin q)) (z : Trial k q) :
    0 ≤ sweepTrialMass k t S z :=
  sum_nonneg fun _ _ => sweepTapeWeight_nonneg ..

theorem sweepTrialMass_count {q : ℕ} (k : Fin 3) (t : FirstCover.Timeline)
    (S : Finset (Fin q)) (z : Trial k q) (hlive : sweepTrialMass k t S z ≠ 0) :
    (UnionLaw.atCenter (Refresh.relSites k z) 0).card = (t.state (Fin.last 11)).1.val := by
  have hex : ∃ M, sweepTapeWeight k t S z.1 M z.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hlive (sum_eq_zero fun M _ => hall M)
  obtain ⟨M, hM⟩ := hex
  unfold sweepTapeWeight at hM
  split_ifs at hM with hcond
  · have hlast := (hcond.2.1 10).2.1
    rw [Refresh.center_zero]
    change (UnionLaw.atCenter (Refresh.finalSites k z.2) ((Event.path k z.1).site 44)).card = _
    have heq : UnionLaw.atCenter (Refresh.finalSites k z.2) ((Event.path k z.1).site 44) =
        Refresh.sameSite (bundle45 k z.2) (Event.path k z.1) 10 4 := by
      ext l
      simp [UnionLaw.atCenter, Refresh.finalSites, Refresh.sameSite, bundle45]
    rw [heq]
    exact hlast.symm
  · exact (hM rfl).elim

private theorem sum_cappedBill_le {V L I : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (s : V → L → Site) (x : Site) (D : Finset I) (F : I → V → ℚ) :
    ∑ m ∈ D, UnionLaw.cappedBill s x (F m) ≤ UnionLaw.cappedBill s x (fun v => ∑ m ∈ D, F m v) := by
  unfold UnionLaw.cappedBill
  refine le_min ?_ ?_
  · calc ∑ m ∈ D, min (avg (F m)) (UnionLaw.columnBill s x (F m))
        ≤ ∑ m ∈ D, avg (F m) := sum_le_sum fun m _ => min_le_left _ _
      _ = avg (fun v => ∑ m ∈ D, F m v) := by unfold avg; rw [← sum_div, sum_comm]
  · calc ∑ m ∈ D, min (avg (F m)) (UnionLaw.columnBill s x (F m))
        ≤ ∑ m ∈ D, UnionLaw.columnBill s x (F m) := sum_le_sum fun m _ => min_le_right _ _
      _ = UnionLaw.columnBill s x (fun v => ∑ m ∈ D, F m v) := by
          unfold UnionLaw.columnBill avg
          simp only [← sum_div, sum_ite_eq, ite_mul, sum_mul, mul_sum]
          rw [sum_comm]
          refine congrArg (· / _) (sum_congr rfl fun v _ => ?_)
          rw [sum_comm]
          refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
          rw [sum_comm]
          refine congrArg (· / _) (sum_congr rfl fun a _ => ?_)
          split_ifs <;> simp

private theorem site45_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    (Event.path k (Refresh.rerank k x v)).site 45 = (Event.path k x).site 45 := by
  have hend := Refresh.end_rerank k x v
  have h44 : (Event.path k (Refresh.rerank k x v)).site 44 = (Event.path k x).site 44 :=
    congrArg Contacts.End.x hend
  have hd44 : (Event.path k (Refresh.rerank k x v)).dir 44 = (Event.path k x).dir 44 :=
    congrArg Contacts.End.d0 hend
  rw [(Event.path k (Refresh.rerank k x v)).follows, (Event.path k x).follows, h44, hd44]

/-- `Event.regular ∧ atPeak ∧ encode = h ∧ arrivalCode = y` is bounded by the `positionMass`
of `sweepTrialMass` via `Start.subset_bound`, `Refresh.swap_average`, `capped_transfer_sweep`,
`UnionLaw.pool_target`, and `UnionLaw.price_from_positions`. -/
theorem sweep_profile_of_positions {q : ℕ} (k : Fin 3) (e : ℕ) (sp : SweepParams)
    (hlo : 46 ≤ q) (hhi : q ≤ 73)
    (h : History) (y : ArrivalProfile) (hy : validProfile k h y)
    (hlast13 : (h.2 10).1.val < 13)
    (hpos : ∀ S : Finset (Fin q), S.card = h.1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → UnionLaw.Shift,
        UnionLaw.positionMass (Refresh.relSites k) 0 δ (sweepTrialMass k (sweepTimeline h y) S) ≤
          ((sp.guard : ℚ) / 2048) ^ n.val *
            ((((Event.width k - 1) ^ (q - h.1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ) *
              ∏ z : Fin 11, (sweepTariff sp).entry k 44 (sweepTimeline h y)
                (fun _ _ => false) z none none)) :
    prob q (fun a r =>
      ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧ encode k a r = h) ∧
        arrivalCode k a r = y) ≤
      startMass k q h.1 *
        ((if (h.2 10).1.val < 13 then UnionLaw.guardPrice UnionLaw.guardCounts (h.2 10).1.val sp.guard else 0) *
          ∏ b : Fin 11, sweepEntry k b (sp.pAt b) (sp.rhoAt b) (previousCount h b) (h.2 b).1 (y b)) := by
  let t := sweepTimeline h y
  let p := sweepTariff sp
  let K : ℚ := ∏ z : Fin 11, p.entry k 44 t (fun _ _ => false) z none none
  let K_sweep : ℚ := ∏ b : Fin 11, sweepEntry k b (sp.pAt b) (sp.rhoAt b) (previousCount h b) (h.2 b).1 (y b)
  have hK_le : K ≤ K_sweep := by
    refine prod_le_prod (fun z _ => ?_) (fun z _ => sweepTariff_entry_le k sp h y _ z)
    unfold Tariff.entry
    rw [FirstCover.Rank.direct_eq]
    unfold FirstCover.Rank.bill
    split_ifs
    · apply mul_nonneg (by positivity)
      apply div_nonneg (sum_nonneg fun x _ => mul_nonneg (by positivity) (FirstCover.Slots.toll0 ..))
      positivity
    · exact le_rfl
  -- Step 1: Bound the LHS via `Start.subset_bound`
  have hzero : ∀ (a : Bucket q) (r : Ticket),
      (Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a).card ≠ h.1.val →
      Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
        encode k a r = h) ∧ arrivalCode k a r = y) a r = 0 := by
    intro a r hne
    unfold Masks.ind
    rw [if_neg]
    rintro ⟨⟨⟨_, hpk⟩, henc⟩, harr⟩
    exact hne (sweep_counts_of_encode k a r h y hpk.1 henc harr).2
  have hstart_eq :
      (Start.binomial (Fintype.card (Fin (Event.width k))) q h.1.val : ℚ) /
        ((Fintype.card (Fin (Event.width k)) ^ q : ℕ) : ℚ) = startMass k q h.1 := by
    unfold Start.binomial startMass Event.width
    simp [Fintype.card_fin]
  have hsub := Start.subset_bound (Refresh.unpackTicket k) q h.1.val (Event.owner k)
    (Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
      encode k a r = h) ∧ arrivalCode k a r = y))
    hzero (UnionLaw.guardPrice UnionLaw.guardCounts (h.2 10).1.val sp.guard * K) ?_
  · rw [hstart_eq] at hsub
    refine hsub.trans ?_
    rw [if_pos hlast13]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hK_le (UnionLaw.guardPrice0 ..))
      (startMass_nonneg k q h.1)
  -- Step 2: For each fixed `S` with `S.card = h.1.val`, bound `avg_r (fiber S ...)`
  intro S hS
  have hfib_le : avg (fun r : Ticket =>
      Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
        (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ∧ arrivalCode k a r = y) a r) /
        ((Event.width k ^ q : ℕ) : ℚ)) ≤
      avg (fun r : Ticket =>
        UnionLaw.cappedBill (Refresh.finalSites k) ((Event.path k r).site 44)
          (fun v => sweepTrialMass k t S (r, v))) := by
    have hrew : ∀ r : Ticket,
        Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
          (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) a r) /
          ((Event.width k ^ q : ℕ) : ℚ) =
        avg (fun a : Bucket q =>
          if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S then
            Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
              encode k a r = h) ∧ arrivalCode k a r = y) a r
          else 0) := by
      intro r
      have hfa := Start.fiber_average (Refresh.unpackTicket k) (Event.owner k r) S
        (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ∧ arrivalCode k a r = y) a r)
      rw [Fintype.card_fin] at hfa
      exact hfa.symm
    simp_rw [hrew]
    let rerankPair : (Ticket × Bucket q) × Pool (Option (Fin q)) Ranks →
        (Ticket × Bucket q) × Pool (Option (Fin q)) Ranks :=
      fun ⟨⟨r, a⟩, u⟩ =>
        let r' := Refresh.rerank k r (u none)
        let a' := fun l => Refresh.rerank k (a l) (u (some l))
        let u' : Pool (Option (Fin q)) Ranks := fun o z =>
          match o with
          | none => (Paths.splitRanks r.2).1 z
          | some l => (Paths.splitRanks (a l).2).1 z
        ((r', a'), u')
    have hinv : Function.Involutive rerankPair := by
      rintro ⟨⟨r, a⟩, u⟩
      dsimp only [rerankPair]
      apply Prod.ext
      · apply Prod.ext
        · exact Refresh.rerank_self k r _
        · funext l; exact Refresh.rerank_self k (a l) _
      · funext o z
        cases o with
        | none => exact Refresh.rank_rerank k r (u none) z
        | some l => exact Refresh.rank_rerank k (a l) (u (some l)) z
    have hprod_avg : avg (fun r : Ticket => avg (fun a : Bucket q =>
        if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S then
          Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) a r
        else 0)) =
      avg (fun z : Ticket × Bucket q =>
        if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k z.1) z.2 = S then
          Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) z.2 z.1
        else 0) := by
      unfold avg
      rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← div_div, ← sum_div]
    rw [hprod_avg]
    letI : Nonempty (Pool (Option (Fin q)) Ranks) :=
      ⟨fun _ z => ⟨0, (Paths.limits z.val).1⟩⟩
    rw [Refresh.swap_average rerankPair hinv]
    have hinner : ∀ z : Ticket × Bucket q,
        avg (fun u : Pool (Option (Fin q)) Ranks =>
          let z' := (rerankPair (z, u)).1
          if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k z'.1) z'.2 = S then
            Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
              encode k a r = h) ∧ arrivalCode k a r = y) z'.2 z'.1
          else 0) ≤
        ∑ M : Fin 11 → FirstCover.Miss,
          if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k z.1) z.2 = S ∧
              Guard (Event.terminal k ∘ z.2) (Event.terminal k z.1) ∧
              Refresh.tapeCounts (Event.tapes k z.2) (Event.path k z.1) t ∧
              sweepCovered45 (Event.tapes k z.2) (Event.path k z.1) M then
            Refresh.maskRate (Event.tapes k z.2) (Event.path k z.1) M
          else 0 := by
      intro ⟨r, a⟩
      rw [show (∑ M : Fin 11 → FirstCover.Miss,
            if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S ∧
                Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
                Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t ∧
                sweepCovered45 (Event.tapes k a) (Event.path k r) M then
              Refresh.maskRate (Event.tapes k a) (Event.path k r) M
            else 0) =
          avg (fun u : Pool (Option (Fin q)) Ranks =>
            let M := Refresh.tapeMask (Event.tapes k a) (Event.path k r) u
            if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S ∧
                Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
                Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t ∧
                sweepCovered45 (Event.tapes k a) (Event.path k r) M then 1 else 0) by
        rw [← Refresh.law_average (Refresh.tapeMask (Event.tapes k a) (Event.path k r))]
        refine sum_congr rfl fun M _ => ?_
        unfold Refresh.maskRate
        split_ifs <;> simp]
      refine avgMono fun u => ?_
      dsimp only [rerankPair]
      set r' := Refresh.rerank k r (u none)
      set a' := fun l => Refresh.rerank k (a l) (u (some l))
      have hpos44 : ∀ l i, i ≤ 44 → (Event.path k (a' l)).site i = (Event.path k (a l)).site i :=
        fun l i hi => Refresh.site_rerank k (a l) (u (some l)) i hi
      have hdir44 : ∀ l i, i < 44 → (Event.path k (a' l)).dir i = (Event.path k (a l)).dir i :=
        fun l i hi => Refresh.dir_rerank k (a l) (u (some l)) i hi
      have hpos45 : ∀ l, (Event.path k (a' l)).site 45 = (Event.path k (a l)).site 45 :=
        fun l => site45_rerank k (a l) (u (some l))
      have hrpos44 : ∀ i, i ≤ 44 → (Event.path k r').site i = (Event.path k r).site i :=
        fun i hi => Refresh.site_rerank k r (u none) i hi
      have hrdir44 : ∀ i, i < 44 → (Event.path k r').dir i = (Event.path k r).dir i :=
        fun i hi => Refresh.dir_rerank k r (u none) i hi
      have hown : ∀ l, Event.owner k (a' l) = Event.owner k (a l) := fun l =>
        congrArg (fun x => x.1.1) (Refresh.draw_rerank k (a l) (u (some l)))
      have hrown : Event.owner k r' = Event.owner k r :=
        congrArg (fun x => x.1.1) (Refresh.draw_rerank k r (u none))
      have hend : ∀ l, Event.terminal k (a' l) = Event.terminal k (a l) :=
        fun l => Refresh.end_rerank k (a l) (u (some l))
      have hrend : Event.terminal k r' = Event.terminal k r :=
        Refresh.end_rerank k r (u none)
      have hocc_eq : Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r') a' =
          Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a := by
        ext l
        simp [Start.occupiedBy, InteriorFold.Bands.Boundary.centerSet, Refresh.unpackTicket, hown, hrown]
      have hguard_eq : Guard (Event.terminal k ∘ a') (Event.terminal k r') ↔
          Guard (Event.terminal k ∘ a) (Event.terminal k r) := by
        have : Event.terminal k ∘ a' = Event.terminal k ∘ a := funext hend
        rw [this, hrend]
      have hmask_eq : FirstCover.Rank.rawMask (FirstCover.Rank.unpaid k a' r') =
          Refresh.tapeMask (Event.tapes k a) (Event.path k r) u := by
        funext z
        rw [FirstCover.Rank.ticket_mask]
        ext i
        rw [Refresh.tapeMask, FirstCover.Rank.mem_all, FirstCover.Rank.mem_all]
        have hcen : ∀ l, FirstCover.Rank.centered k z r' (a' l) i ↔
            (Event.tapes k a).pos l (4 * z.val + i.val) = (Event.path k r).site (4 * z.val + i.val) := by
          intro l; unfold FirstCover.Rank.centered Event.tapes
          rw [hpos44 l _ (by omega), hrpos44 _ (by omega)]
        have hfol : ∀ l, FirstCover.Rank.following k z r' (a' l) i ↔
            (Event.tapes k a).dir l (4 * z.val + i.val) = (Event.path k r).dir (4 * z.val + i.val) := by
          intro l; unfold FirstCover.Rank.following Event.tapes
          rw [hdir44 l _ (by omega), hrdir44 _ (by omega)]
        simp only [Function.comp_apply, hcen, hfol, FirstCover.Rank.ticketDigits, Refresh.rank_rerank]
      by_cases hcond : Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r') a' = S ∧
          ((Event.regular k a' r' ∧ MiddleBand.atPeak k true false e a' r') ∧ encode k a' r' = h) ∧
          arrivalCode k a' r' = y
      · obtain ⟨hocc', ⟨⟨hreg', hpk'⟩, henc'⟩, harr'⟩ := hcond
        have hcnt' := (sweep_counts_of_encode k a' r' h y hpk'.1 henc' harr').1
        have hcnt : Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t := by
          intro z
          have hcz := hcnt' z
          have hsame : ∀ j ≤ 4, Refresh.sameSite (Event.tapes k a') (Event.path k r') z j =
              Refresh.sameSite (Event.tapes k a) (Event.path k r) z j := by
            intro j hj; ext l
            simp only [Refresh.sameSite, Event.tapes, mem_filter, mem_univ, true_and]
            rw [hpos44 l _ (by omega), hrpos44 _ (by omega)]
          have hfr : Ordering.freshSet (Refresh.sameSite (Event.tapes k a') (Event.path k r') z) =
              Ordering.freshSet (Refresh.sameSite (Event.tapes k a) (Event.path k r) z) := by
            unfold Ordering.freshSet
            refine biUnion_congr rfl fun j hj => ?_
            have := mem_range.mp hj
            rw [hsame (j + 1) (by omega), hsame j (by omega)]
          rw [hsame 0 (by decide), hsame 4 le_rfl, hfr] at hcz
          exact hcz
        have hcov' := sweep_regular_covered45 k a' r' hlo hhi hreg'
        rw [hmask_eq] at hcov'
        -- Transport `sweepCovered45` from `(a', r')` to `(a, r)` (both paths agree on all `i ≤ 45`, `dir` on `i < 44`)
        have hcov : sweepCovered45 (Event.tapes k a) (Event.path k r)
            (Refresh.tapeMask (Event.tapes k a) (Event.path k r) u) := by
          intro z i hi
          have hs44 : 4 * z.val + i.val < 44 := by have := z.isLt; have := i.isLt; omega
          have hD : Donor.siteD (Event.path k r') (4 * z.val + i.val) = Donor.siteD (Event.path k r) (4 * z.val + i.val) := by
            unfold Donor.siteD; rw [hrpos44 _ (by omega), hrdir44 _ (by omega)]
          have hO : Donor.siteO (Event.path k r') (4 * z.val + i.val) = Donor.siteO (Event.path k r) (4 * z.val + i.val) := by
            unfold Donor.siteO; rw [hrpos44 _ (by omega), hrdir44 _ (by omega)]
          have hOut : Contacts.Cover.outer (Event.path k r') (4 * z.val + i.val) =
              Contacts.Cover.outer (Event.path k r) (4 * z.val + i.val) := by
            unfold Contacts.Cover.outer Contacts.Sibling; rw [hrpos44 _ (by omega), hrdir44 _ (by omega)]
          have hComp : Refresh.complete (Event.path k r') (4 * z.val + i.val) =
              Refresh.complete (Event.path k r) (4 * z.val + i.val) := by
            unfold Refresh.complete; split_ifs with h43
            · rw [hrdir44 43 (by decide)]
            · rfl
          have hMark : ∀ i0 x0, Donor.markerSite (Event.path k r') (4 * z.val + i.val) i0 x0 =
              Donor.markerSite (Event.path k r) (4 * z.val + i.val) i0 x0 := by
            intro i0 x0; unfold Donor.markerSite Donor.outerChild
            rw [hrpos44 _ (by omega), hrdir44 _ (by omega)]
          rcases hcov' z i hi with ⟨l, hl⟩ | ⟨l, hl⟩ | hrest
          · exact Or.inl ⟨l, by simpa [Event.tapes, hpos44 l _ (by omega), hD] using hl⟩
          · exact Or.inr (Or.inl ⟨l, by simpa [Event.tapes, hpos44 l _ (by omega), hO] using hl⟩)
          · refine Or.inr (Or.inr ?_)
            split_ifs at hrest ⊢ with hs36
            · rw [hOut, grid_occupied_congr (Event.path k r) _ hs36 hpos44] at hrest
              exact hrest
            · rw [hComp] at hrest
              obtain ⟨A, hA, hfound⟩ := hrest
              refine ⟨A, hA, fun u0 hu0 => ?_⟩
              obtain ⟨l, hl⟩ := hfound u0 hu0
              have hins := Refresh.complete_inside hA hu0
              rw [Refresh.found] at hl ⊢
              rw [hMark] at hl
              by_cases h45 : 4 * z.val + i.val + 2 + u0.1 = 45
              · rw [h45] at hl ⊢; exact ⟨l, by simpa [Event.tapes, hpos45 l] using hl⟩
              · exact ⟨l, by simpa [Event.tapes, hpos44 l _ (by omega)] using hl⟩
        rw [hocc_eq] at hocc'
        have hguard : Guard (Event.terminal k ∘ a) (Event.terminal k r) := hguard_eq.mp hreg'.2
        simp [Masks.ind, hocc', hguard, hcnt, hcov]
      · have hzero_lhs : (if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r') a' = S then
            Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
              encode k a r = h) ∧ arrivalCode k a r = y) a' r' else 0) = 0 := by
          unfold Masks.ind; split_ifs <;> simp_all
        rw [hzero_lhs]
        split_ifs <;> norm_num
    refine (avg_order hinner).trans ?_
    rw [show avg (fun z : Ticket × Bucket q => ∑ M : Fin 11 → FirstCover.Miss,
          if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k z.1) z.2 = S ∧
              Guard (Event.terminal k ∘ z.2) (Event.terminal k z.1) ∧
              Refresh.tapeCounts (Event.tapes k z.2) (Event.path k z.1) t ∧
              sweepCovered45 (Event.tapes k z.2) (Event.path k z.1) M then
            Refresh.maskRate (Event.tapes k z.2) (Event.path k z.1) M
          else 0) =
        avg (fun r : Ticket => ∑ M : Fin 11 → FirstCover.Miss,
          avg (fun a : Bucket q =>
            if Guard (Event.terminal k ∘ a) (Event.terminal k r) then
              if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S ∧
                  Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t ∧
                  sweepCovered45 (Event.tapes k a) (Event.path k r) M then
                Refresh.maskRate (Event.tapes k a) (Event.path k r) M
              else 0
            else 0)) by
      unfold avg
      rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← div_div, ← sum_div]
      refine congrArg (· / _) (sum_congr rfl fun r _ => ?_)
      rw [← sum_div, sum_comm]
      refine congrArg (· / _) (sum_congr rfl fun M _ => sum_congr rfl fun a _ => ?_)
      by_cases hg : Guard (Event.terminal k ∘ a) (Event.terminal k r) <;> simp [hg]]
    refine avg_order fun r => ?_
    refine (sum_le_sum fun M _ => ?_).trans (sum_cappedBill_le (Refresh.finalSites k)
      ((Event.path k r).site 44) univ (fun M v => sweepTapeWeight k t S r M v))
    refine capped_transfer_sweep k r
      (fun a => if Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a = S ∧
          Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t ∧
          sweepCovered45 (Event.tapes k a) (Event.path k r) M then
        Refresh.maskRate (Event.tapes k a) (Event.path k r) M else 0)
      (fun v => sweepTapeWeight k t S r M v)
      (fun a => by split_ifs; exact Refresh.maskRate_nonneg ..; exact le_rfl)
      (fun v => sweepTapeWeight_nonneg k t S r M v) ?_
    intro a v hown hpos44 hdir44 htip45
    unfold sweepTapeWeight
    split_ifs with h1 h2
    · have hrate := Refresh.rate_before k a r (p := bundle45 k v) hpos44 hdir44 M
      exact le_of_eq hrate.symm
    · exfalso; apply h2
      have hocc_eq : InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) =
          Start.occupiedBy (Refresh.unpackTicket k) (Event.owner k r) a := by
        ext l; simp [Start.occupiedBy, InteriorFold.Bands.Boundary.centerSet, Refresh.unpackTicket, hown]
      have hcnt_iff : Refresh.tapeCounts (bundle45 k v) (Event.path k r) t ↔
          Refresh.tapeCounts (Event.tapes k a) (Event.path k r) t := by
        rw [Refresh.counts_before k a r t (p := bundle45 k v) hpos44,
            Refresh.counts_before k a r t (p := Event.tapes k a) (fun _ _ _ => rfl)]
      refine ⟨hocc_eq.trans h1.1, hcnt_iff.mpr h1.2.1, ?_⟩
      exact sweepCovered45_mono (Event.path k r) M hpos44 htip45 h1.2.2
    · exact Refresh.maskRate_nonneg ..
    · exact le_rfl
  -- Step 3: Average over `r`, apply `UnionLaw.pool_target` + `UnionLaw.price_from_positions`
  have havg : avg (fun r => Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
        (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ∧ arrivalCode k a r = y) a r)) ≤
      UnionLaw.cappedBill (Refresh.relSites k) 0 (sweepTrialMass k t S) * ((Event.width k ^ q : ℕ) : ℚ) := by
    have hmul : avg (fun r => Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
          (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) a r) / ((Event.width k ^ q : ℕ) : ℚ)) ≤
        UnionLaw.cappedBill (Refresh.relSites k) 0 (sweepTrialMass k t S) :=
      hfib_le.trans (UnionLaw.pool_target (Refresh.finalSites k)
        (fun r => (Event.path k r).site 44) (fun r v => sweepTrialMass k t S (r, v)))
    have hdiv : avg (fun r => Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
          (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) a r) / ((Event.width k ^ q : ℕ) : ℚ)) =
        avg (fun r => Start.fiber (Refresh.unpackTicket k) (Event.owner k r) S
          (fun a => Masks.ind (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
            encode k a r = h) ∧ arrivalCode k a r = y) a r)) / ((Event.width k ^ q : ℕ) : ℚ) := by
      unfold avg; rw [← sum_div, div_right_comm]
    rw [hdiv] at hmul
    exact (div_le_iff₀ (by unfold Event.width; positivity)).mp hmul
  refine havg.trans ?_
  have hprice := UnionLaw.price_from_positions (Refresh.relSites k) 0 (h.2 10).1.val sp.guard
    (sweepTrialMass k t S) (sweepTrialMass_nonneg k t S)
    (fun z hl => by simpa [t, sweepTimeline_state_last] using sweepTrialMass_count k t S z hl)
    ((((Event.width k - 1) ^ (q - h.1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ) * K)
    (hpos S hS)
  refine (mul_le_mul_of_nonneg_right hprice (by positivity)).trans (le_of_eq ?_)
  have hw0 : ((Event.width k ^ q : ℕ) : ℚ) ≠ 0 := by unfold Event.width; positivity
  field_simp [hw0]

end
#print axioms sweep_regular_covered45
#print axioms sweepCovered45_mono
#print axioms capped_transfer_sweep
#print axioms sweep_profile_of_positions
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepTransportCap
