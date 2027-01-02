import Uniform2752SweepDonorPrice
import Uniform2752SweepTransport
import Uniform2752LargeFirstReadBoardCost
import Uniform2752LargeFirstReadSinkBudget
import Uniform2752LargeFirstReadRunScale
import Uniform2752InteriorBandOccupied

/-!
# Board site model, root selection, and incoming price bounds for Heavy `3.1.2` (`sweepRetained`)

Instantiates `FirstCover.Tariff.Board` with `G = H = N = Empty`, `c = Change.normal`, and
`B = SweepSlot k` (all reachable early + late marker slots with `1024 < Event.width k * 2^date`).
Proves:
1. `earlyMarkerCoord_valid`, `earlyMarkerCoord_inj`, `earlyMarkerCoord_surj`, `grid_segment_card`:
   exact 1-to-1 bijection between `RootMarker` (excluding `D, O`) and `Donor.markerSites`.
2. `sweepRoot_select`: discharges `Donor.acquire` for all 44 roots (`0..35` active/const, `36..43` late)
   from `SweepSelectionCert.ratios_ok` and `checkTripleSelection`.
3. `sweepBoard_price`: discharges the `price` inequality of `Donor.unresolved_bound` for every
   site on `SweepBoard` (early/late markers, guard endpoints, and arrival/entry runs) from
   `checkTripleTransferDAG`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepBoardPrice
open Finset Contacts Paths Batch MiddleBand SweepMatrix SweepDirected SweepTransport
open LargePort.Donor LargePort.SweepSelection LargePort.SweepSelectionCert
open LargePort.SweepSelectionSound LargePort.SweepTransfer LargePort.SweepTransferGraph
open LargePort.SweepTransferSound LargePort.SweepDonorRoots LargePort.SweepDonorActive
open LargePort.SweepDonorPrice FirstCover FirstCover.Tariff FirstCover.Refresh
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## 1. Exact bijection between `RootMarker` and `{D, O} ∪ Donor.markerSites` -/

/-- Explicit list of all 260 small `(i, x)` pairs in exact weight order matching `smallWeightList`. -/
def smallPairsList : List (ℕ × ℕ) :=
  [(7, 0), (7, 128)] ++
  ([(6, 0), (6, 64)] ++ (List.range 127).map fun j => (7, j + 1)) ++
  ([(5, 0), (5, 32)] ++ (List.range 63).map fun j => (6, j + 1)) ++
  ([(4, 0), (4, 16)] ++ (List.range 31).map fun j => (5, j + 1)) ++
  ([(3, 0), (3, 8)] ++ (List.range 15).map fun j => (4, j + 1)) ++
  ([(2, 0), (2, 4)] ++ (List.range 7).map fun j => (3, j + 1)) ++
  ([(1, 0), (1, 2)] ++ (List.range 3).map fun j => (2, j + 1))

/-- Map every `RootMarker` (other than `D = .big 0`, `O = .big 1`) to its `(i, x)` marker coordinates. -/
def earlyMarkerCoord : RootMarker → ℕ × ℕ
  | .big ⟨2, _⟩ => (0, 0)
  | .big ⟨3, _⟩ => (0, 1)
  | .big ⟨4, _⟩ => (1, 1)
  | .big _ => (0, 0)
  | .small i => smallPairsList.getD i.val (0, 0)

theorem smallPairsList_length : smallPairsList.length = 260 := by decide +kernel

theorem earlyMarkerCoord_valid :
    ∀ m : RootMarker, m ≠ .big 0 → m ≠ .big 1 →
      (earlyMarkerCoord m).1 ≤ 7 ∧ (earlyMarkerCoord m).2 ≤ 2 ^ (earlyMarkerCoord m).1 ∧
      markerWeight (earlyMarkerCoord m).1 (earlyMarkerCoord m).2 = rootMarkerWeight m := by
  decide +kernel

theorem earlyMarkerCoord_inj :
    ∀ m1 m2 : RootMarker, m1 ≠ .big 0 → m1 ≠ .big 1 → m2 ≠ .big 0 → m2 ≠ .big 1 →
      earlyMarkerCoord m1 = earlyMarkerCoord m2 → m1 = m2 := by
  decide +kernel

theorem earlyMarkerCoord_surj :
    ∀ i : Fin 8, ∀ x : Fin 129, x.val ≤ 2 ^ i.val →
      ∃ m : RootMarker, m ≠ .big 0 ∧ m ≠ .big 1 ∧ earlyMarkerCoord m = (i.val, x.val) := by
  decide +kernel

theorem grid_segment_card :
    ∀ i : Fin 8, ∀ x : Fin 129, x.val ≤ 2 ^ i.val →
      (Contacts.Sieve.Later.Grid.segment (i, x)).card = markerWeight i.val x.val := by
  decide +kernel

private theorem ratioTable_deg_bounds :
    ratioTable.all (fun e => decide (1 ≤ e.d ∧ e.d ≤ 4)) = true := by
  decide +kernel

/-! ## 2. Unreachability of `placed` sites when `width * 2^s ≤ 1024` -/

theorem path_site_lt {width : ℕ} (w : Path) (h0 : (w.site 0).val < width)
    (s : ℕ) (hsmall : width * 2 ^ s ≤ 2049) :
    (w.site s).val < width * 2 ^ s := by
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    have hprev := ih (by have : width * 2 ^ s ≤ width * 2 ^ (s + 1) := by rw [pow_succ]; omega
                         omega)
    rw [w.follows]
    change (2 * (w.site s).val + (w.dir s).toNat) % 2049 < width * 2 ^ (s + 1)
    have hb : (w.dir s).toNat ≤ 1 := by cases w.dir s <;> decide
    have hlt : 2 * (w.site s).val + (w.dir s).toNat < width * 2 ^ (s + 1) := by
      rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hsmall)]
    exact hlt

theorem placed_unreachable {width : ℕ} (w v : Path)
    (hw0 : (w.site 0).val < width) (hv0 : (v.site 0).val < width)
    (a h site : ℕ) (hp : Donor.placed w a h site)
    (hsmall : width * 2 ^ (a + h) ≤ 1024) :
    (v.site (a + h)).val ≠ site % 2049 := by
  obtain ⟨x, hx, heq⟩ := hp
  have hwa := path_site_lt w hw0 a (by
    have : width * 2 ^ a ≤ width * 2 ^ (a + h) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a h))
    omega)
  have hvs := path_site_lt v hv0 (a + h) (by omega)
  have hmul : (w.site a).val * 2 ^ h + x ≤ width * 2 ^ (a + h) := by
    have h1 : ((w.site a).val + 1) * 2 ^ h ≤ width * 2 ^ (a + h) := by
      rw [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hwa
    have h2 : (w.site a).val * 2 ^ h + x ≤ ((w.site a).val + 1) * 2 ^ h := by
      rw [add_mul, one_mul]; omega
    exact h2.trans h1
  have hlt2049 : (w.site a).val * 2 ^ h + 1024 + x < 2049 := by omega
  rw [heq, Nat.mod_eq_of_lt hlt2049]
  omega

/-! ## 3. Concrete `SweepSlot` type for `Board` -/

abbrev RawSweepSlot :=
  (Fin 36 × RootMarker) ⊕ (Fin 8 × (Unit ⊕ Unit ⊕ (Fin 8 × Fin 129)))

def rawSlotRoot : RawSweepSlot → ℕ
  | .inl (t, _) => t.val
  | .inr (s, _) => 36 + s.val

def rawSlotDate : RawSweepSlot → ℕ
  | .inl (t, .big ⟨0, _⟩) => t.val
  | .inl (t, .big ⟨1, _⟩) => t.val + 1
  | .inl (t, m) => t.val + 2 + (earlyMarkerCoord m).1
  | .inr (s, .inl ()) => 36 + s.val
  | .inr (s, .inr (.inl ())) => 36 + s.val + 1
  | .inr (s, .inr (.inr (i, _))) => 36 + s.val + 2 + i.val

def rawSlotSite (w : Path) : RawSweepSlot → ℕ
  | .inl (t, .big ⟨0, _⟩) => Donor.siteD w t.val
  | .inl (t, .big ⟨1, _⟩) => Donor.siteO w t.val
  | .inl (t, m) => Donor.markerSite w t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2
  | .inr (s, .inl ()) => Donor.siteD w (36 + s.val)
  | .inr (s, .inr (.inl ())) => Donor.siteO w (36 + s.val)
  | .inr (s, .inr (.inr (i, x))) => Donor.markerSite w (36 + s.val) i.val x.val

def rawSlotValid : RawSweepSlot → Prop
  | .inl (t, m) => t.val = 35 → m = .big 0 ∨ m = .big 1 ∨
      (earlyMarkerCoord m ≠ (7, 0) ∧ earlyMarkerCoord m ≠ (7, 128))
  | .inr (_, .inl ()) => True
  | .inr (_, .inr (.inl ())) => True
  | .inr (s, .inr (.inr (i, x))) => 36 + s.val + 2 + i.val ≤ 45 ∧ x.val ≤ 2 ^ i.val

/-- Reachable early/late marker slots on the `Board` (`1024 < Event.width k * 2^date`). -/
abbrev SweepSlot (k : Fin 3) :=
  {b : RawSweepSlot // rawSlotValid b ∧ 1024 < Event.width k * 2 ^ rawSlotDate b}

def sweepOrdinary (k : Fin 3) (w : Path) (b : SweepSlot k) : Retained.Prefix.Interval :=
  Retained.Prefix.atPoint (rawSlotDate b.1) (rawSlotSite w b.1)

theorem rawSlot_placed (w : Path) (b : RawSweepSlot) (hv : rawSlotValid b) :
    Donor.placed w (rawSlotRoot b) (rawSlotDate b - rawSlotRoot b) (rawSlotSite w b) ∧
    rawSlotRoot b ≤ rawSlotDate b ∧ rawSlotDate b - rawSlotRoot b ≤ 9 ∧ rawSlotDate b ≤ 45 := by
  rcases b with ⟨t, m⟩ | ⟨s, u⟩
  · cases m with
    | big i =>
      fin_cases i
      · exact ⟨by simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_D w t.val,
          le_rfl, by simp [rawSlotRoot, rawSlotDate], by have := t.isLt; simp [rawSlotDate]; omega⟩
      · exact ⟨by simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_O w t.val,
          by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate],
          by have := t.isLt; simp [rawSlotDate]; omega⟩
      · have hval := earlyMarkerCoord_valid (.big 2) (by decide) (by decide)
        refine ⟨?_, by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate]; omega,
          by have := t.isLt; simp [rawSlotDate]; omega⟩
        simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_marker w t.val _ _ hval.2.1
      · have hval := earlyMarkerCoord_valid (.big 3) (by decide) (by decide)
        refine ⟨?_, by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate]; omega,
          by have := t.isLt; simp [rawSlotDate]; omega⟩
        simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_marker w t.val _ _ hval.2.1
      · have hval := earlyMarkerCoord_valid (.big 4) (by decide) (by decide)
        refine ⟨?_, by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate]; omega,
          by have := t.isLt; simp [rawSlotDate]; omega⟩
        simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_marker w t.val _ _ hval.2.1
    | small i =>
      have hval := earlyMarkerCoord_valid (.small i) (by decide) (by decide)
      refine ⟨?_, by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate]; omega,
        by have := t.isLt; simp [rawSlotDate]; omega⟩
      simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_marker w t.val _ _ hval.2.1
  · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩
    · exact ⟨by simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_D w (36 + s.val),
        le_rfl, by simp [rawSlotRoot, rawSlotDate], by have := s.isLt; simp [rawSlotDate]; omega⟩
    · exact ⟨by simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_O w (36 + s.val),
        by simp [rawSlotRoot, rawSlotDate], by simp [rawSlotRoot, rawSlotDate],
        by have := s.isLt; simp [rawSlotDate]; omega⟩
    · simp only [rawSlotValid] at hv
      refine ⟨?_, by simp [rawSlotRoot, rawSlotDate], by have := i.isLt; simp [rawSlotRoot, rawSlotDate]; omega, hv.1⟩
      simpa [rawSlotRoot, rawSlotDate, rawSlotSite] using Donor.placed_marker w (36 + s.val) i.val x.val hv.2

theorem rawSlot_normalTarget (w : Path) (b : RawSweepSlot) (hv : rawSlotValid b) :
    Donor.normalTarget w (rawSlotDate b) (rawSlotSite w b) := by
  obtain ⟨hp, hle, hspan, _⟩ := rawSlot_placed w b hv
  exact ⟨rawSlotRoot b, rawSlotDate b - rawSlotRoot b, hp, by omega, hspan⟩

/-! ## 4. Lifting `RootMarker` / late roots onto `Board t .normal Empty (SweepSlot k) Empty h` -/

abbrev SweepBoard (k : Fin 3) (t : Timeline) (h : ℕ) :=
  Board t .normal Empty (SweepSlot k) Empty h

/-- Embed an early `(t, m)` into `SweepBoard` when valid and reachable (`1024 < width * 2^date`). -/
def earlyBoardOpt (k : Fin 3) (tl : Timeline) (h : ℕ) (t : Fin 36) (m : RootMarker) :
    Option (SweepBoard k tl h) :=
  if hok : rawSlotValid (.inl (t, m)) ∧ 1024 < Event.width k * 2 ^ rawSlotDate (.inl (t, m)) then
    some (Board.paid ⟨.inl (t, m), hok.1, hok.2⟩)
  else none

/-- Pull back a `Finset (SweepBoard k tl h)` to `Finset RootMarker` for early root `t : Fin 36`. -/
def pullEarly (k : Fin 3) (tl : Timeline) (h : ℕ) (t : Fin 36)
    (U : Finset (SweepBoard k tl h)) : Finset RootMarker :=
  univ.filter fun m : RootMarker => ∃ x ∈ U, earlyBoardOpt k tl h t m = some x

/-- Active early root on `SweepBoard` for `t : Fin 36`, restricting to reachable markers. -/
def boardActiveRoot {k : Fin 3} {tl : Timeline} {h : ℕ}
    (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (t : Fin 36) (c d : ℕ) (A : List ℕ) (rho88 : ℕ) : Donor.Root (SweepBoard k tl h) where
  coeff U :=
    if ∀ x ∈ U, ∃ m : RootMarker, earlyBoardOpt k tl h t m = some x then
      sweepMarkers.coeff (c : ℚ) d (pullEarly k tl h t U)
    else 0
  edge := Board.excess loc
  a x :=
    match x with
    | .inl (.inr (.inl ⟨.inl (t', m), _⟩)) =>
      if t' = t then ((A.getD (weightIdx (rootMarkerWeight m)) 0 : ℕ) : ℚ) / (2^23 : ℚ) else 0
    | _ => 0
  H := (rho88 : ℚ) / (2^88 : ℚ)
  hc U := by
    split_ifs
    · exact sweepMarkers.coeff_nonneg (c : ℚ) d (by positivity) (fun x => by unfold sweepMarkers; positivity) _
    · exact le_rfl
  hd := Board.excess_nn loc
  ha x := by
    cases x with
    | inl y =>
      rcases y with y | y | y
      · exact le_rfl
      · rcases y with ⟨b, _⟩
        cases b with
        | inl p => dsimp only; split_ifs <;> positivity
        | inr _ => exact le_rfl
      · exact le_rfl
    | inr _ => exact le_rfl
  hh := by positivity

/-- Canonical map from late-forest tip `(i, x)` into `SweepBoard k tl h` for `s : Fin 8`. -/
def lateTipSite (k : Fin 3) (tl : Timeline) (h : ℕ) (s : Fin 8) (u : ℕ × ℕ) : SweepBoard k tl h :=
  let hW : 16 ≤ Event.width k := by fin_cases k <;> decide
  if hu : u.1 < 8 ∧ u.2 < 129 ∧ 36 + s.val + 2 + u.1 ≤ 45 ∧ u.2 ≤ 2 ^ u.1 then
    have hok : 1024 < Event.width k * 2 ^ rawSlotDate (.inr (s, .inr (.inr (⟨u.1, hu.1⟩, ⟨u.2, hu.2.1⟩)))) := by
      have : 2^7 ≤ 2^(36 + s.val + 2 + u.1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [rawSlotDate]; nlinarith
    Board.paid ⟨.inr (s, .inr (.inr (⟨u.1, hu.1⟩, ⟨u.2, hu.2.1⟩))), ⟨hu.2.2.1, hu.2.2.2⟩, hok⟩
  else
    have hD_ok : 1024 < Event.width k * 2 ^ rawSlotDate (.inr (s, .inl ())) := by
      have : 2^7 ≤ 2^(36 + s.val) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [rawSlotDate]; nlinarith
    Board.paid ⟨.inr (s, .inl ()), trivial, hD_ok⟩

/-- Construct the late root on `SweepBoard` for `s : Fin 8` (`turn = 36 + s.val`). -/
def boardLateRoot {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (s : Fin 8) (rho88 : ℕ) : Donor.Root (SweepBoard k tl h) :=
  let hW : 16 ≤ Event.width k := by fin_cases k <;> decide
  let hD_ok : 1024 < Event.width k * 2 ^ rawSlotDate (.inr (s, .inl ())) := by
    have : 2^7 ≤ 2^(36 + s.val) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [rawSlotDate]; nlinarith
  let hO_ok : 1024 < Event.width k * 2 ^ rawSlotDate (.inr (s, .inr (.inl ()))) := by
    have : 2^7 ≤ 2^(36 + s.val + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [rawSlotDate]; nlinarith
  let siteD : SweepBoard k tl h := Board.paid ⟨.inr (s, .inl ()), trivial, hD_ok⟩
  let siteO : SweepBoard k tl h := Board.paid ⟨.inr (s, .inr (.inl ())), trivial, hO_ok⟩
  let tips : Finset (Finset (SweepBoard k tl h)) :=
    (Refresh.complete w (36 + s.val)).image fun A => A.image (lateTipSite k tl h s)
  let isLate : SweepBoard k tl h → Prop := fun x =>
    match x with
    | .inl (.inr (.inl ⟨.inr (s', _), _⟩)) => s' = s
    | _ => False
  lateRoot (Board.excess loc) (Board.excess_nn loc) siteD siteO tips isLate ((rho88 : ℚ) / 2^88) (by positivity)

/-- Build the root at turn `s < 44` from `TripleCertData`. -/
def sweepRootAt {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) (s : ℕ) : Donor.Root (SweepBoard k tl h) :=
  if hs36 : s < 36 then
    let bd := Contacts.SweepWaveBooks.bookOf tr.q
    let c := (Contacts.Wave.coverage tr.q bd.z bd.u bd.d).getD s 0
    let er := tr.early.getD s ⟨0, 0, []⟩
    let rd := ratioTable.getD er.rIdx ⟨0, 2, 0, [], [], []⟩
    let rho88 := tr.rho88.getD s 0
    let N := rd.M + 5 * (rd.r * 2048 ^ (rd.d - 1) * c ^ rd.d)
    let denom := (2048 * c) ^ rd.d
    if 0 < c ∧ N < denom then
      boardActiveRoot loc ⟨s, hs36⟩ c rd.d er.A rho88
    else
      constRoot (Board.excess loc) (Board.excess_nn loc) ((rho88 : ℚ) / 2^88) (by positivity)
  else if hs44 : s < 44 then
    boardLateRoot w loc ⟨s - 36, by omega⟩ (tr.rho88.getD s 0)
  else
    constRoot (Board.excess loc) (Board.excess_nn loc) 1 (by norm_num)

/-- The full 44-root list `s = 0..43`. -/
def sweepAllRoots {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) : List (Donor.Root (SweepBoard k tl h)) :=
  (List.range 44).map (sweepRootAt w loc tr)

/-- The board price function `P : SweepBoard k tl h → ℚ`. -/
def sweepBoardP {k : Fin 3} {tl : Timeline} {h : ℕ}
    (p : Tariff) (r : Ticket) (x : p.History k tl .normal)
    (tr : TripleCertData) (sp : SweepParams) : SweepBoard k tl h → ℚ
  | .inl (.inl e) => Empty.elim e
  | .inl (.inr (.inl b)) => (tr.P.getD (rawSlotDate b.1) 0 : ℚ) / 2048
  | .inl (.inr (.inr _)) => (sp.guard : ℚ) / 2048
  | .inr (.inl a) => Board.runRate r x (p.rates k).law a
  | .inr (.inr e) => Empty.elim e

theorem sweepBoardP_nonneg {k : Fin 3} {tl : Timeline} {h : ℕ}
    (p : Tariff) (r : Ticket) (x : p.History k tl .normal)
    (tr : TripleCertData) (sp : SweepParams) (z : SweepBoard k tl h) :
    0 ≤ sweepBoardP p r x tr sp z := by
  rcases z with (e | b | i) | (a | e)
  · exact Empty.elim e
  · unfold sweepBoardP; positivity
  · unfold sweepBoardP; positivity
  · exact Board.runRate_nn r x (p.rates k).law a
  · exact Empty.elim e

/-! ## 5. Selection bound (`select`) for all 44 roots -/

private theorem earlyBoardOpt_inj {k : Fin 3} {tl : Timeline} {h : ℕ} (t : Fin 36)
    {m1 m2 : RootMarker} {x : SweepBoard k tl h}
    (h1 : earlyBoardOpt k tl h t m1 = some x) (h2 : earlyBoardOpt k tl h t m2 = some x) :
    m1 = m2 := by
  unfold earlyBoardOpt at h1 h2
  split_ifs at h1 h2 with ok1 ok2
  have eq := Option.some.inj (h1.symm.trans h2)
  have eq' := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj eq)))
  exact (Prod.mk.inj (Sum.inl.inj eq')).2

/-- Selection bound for `boardActiveRoot` from `activeRoot_select_of_cert`. -/
theorem boardActiveRoot_select {k : Fin 3} {tl : Timeline} {h : ℕ}
    (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (t : Fin 36) {r d c hv rho88 M : ℕ} {A one rNum rDen : List ℕ}
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hc : 0 < c)
    (hlt : M + 5 * (r * 2048 ^ (d - 1) * c ^ d) < (2048 * c) ^ d)
    (hratio : checkRatioEntry r d M one rNum rDen = true)
    (hsel : checkRootSelection r d c hv rho88 A M one rNum rDen = true)
    (P : SweepBoard k tl h → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hmax : ∀ m : RootMarker, ∀ x, earlyBoardOpt k tl h t m = some x → P x ≤ (r : ℚ) / 2048)
    (J : Finset (SweepBoard k tl h)) :
    Donor.acquire (boardActiveRoot loc t c d A rho88).coeff P J ≤
      (boardActiveRoot loc t c d A rho88).H * ∏ x ∈ J, (boardActiveRoot loc t c d A rho88).a x := by
  by_cases hJ : ∀ x ∈ J, ∃ m : RootMarker, earlyBoardOpt k tl h t m = some x
  · let Pm : RootMarker → ℚ := fun m => match earlyBoardOpt k tl h t m with | some x => P x | none => 0
    have hPm : ∀ m, 0 ≤ Pm m := fun m => by
      dsimp only [Pm]; cases earlyBoardOpt k tl h t m with | none => exact le_rfl | some x => exact hP x
    have hloc : ∀ U, (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).coeff U ≠ 0 →
        ∀ m ∈ U, Pm m ≤ (r : ℚ) / 2048 := by
      intro U _ m _
      dsimp only [Pm]
      cases hm : earlyBoardOpt k tl h t m with
      | none => positivity
      | some x => exact hmax m x hm
    have hact := activeRoot_select_of_cert (fun _ _ => 0) (fun _ _ => le_rfl) hd1 hd4 hc hlt
      hratio hsel Pm hPm hloc (pullEarly k tl h t J)
    have hprod_eq : (∏ x ∈ J, (boardActiveRoot loc t c d A rho88).a x) =
        ∏ m ∈ pullEarly k tl h t J, (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).a m := by
      refine Finset.prod_bij (fun x hx => (hJ x hx).choose) ?_ ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, x, hx, (hJ x hx).choose_spec⟩
      · intro x1 hx1 x2 hx2 heq
        have s1 := (hJ x1 hx1).choose_spec
        have s2 := (hJ x2 hx2).choose_spec
        rw [heq] at s1
        exact Option.some.inj (s1.symm.trans s2)
      · intro m hm
        obtain ⟨x, hx, hmx⟩ := (mem_filter.mp hm).2
        exact ⟨x, hx, earlyBoardOpt_inj t (hJ x hx).choose_spec hmx⟩
      · intro x hx
        have hmx := (hJ x hx).choose_spec
        unfold earlyBoardOpt at hmx
        split_ifs at hmx with hok
        have eq := Option.some.inj hmx
        rw [← eq]
        simp [boardActiveRoot, activeRoot, Board.paid]
    rw [hprod_eq]
    refine le_trans ?_ hact
    unfold Donor.acquire
    let good := univ.filter fun U : Finset (SweepBoard k tl h) =>
      J ⊆ U ∧ ∀ x ∈ U, ∃ m : RootMarker, earlyBoardOpt k tl h t m = some x
    have hlhs' : (∑ U : Finset (SweepBoard k tl h),
        if J ⊆ U then (boardActiveRoot loc t c d A rho88).coeff U * ∏ x ∈ U, P x else 0) =
        ∑ U ∈ good, sweepMarkers.coeff (c : ℚ) d (pullEarly k tl h t U) * ∏ x ∈ U, P x := by
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      by_cases h1 : J ⊆ U <;> by_cases h2 : ∀ x ∈ U, ∃ m, earlyBoardOpt k tl h t m = some x <;>
        simp [boardActiveRoot, h1, h2]
    rw [hlhs']
    have hinj : Set.InjOn (pullEarly k tl h t) (↑good) := by
      intro U1 hU1 U2 hU2 heq
      have h1 := (mem_filter.mp hU1).2.2
      have h2 := (mem_filter.mp hU2).2.2
      ext x
      constructor
      · intro hx1
        obtain ⟨m, hmx⟩ := h1 x hx1
        have hm1 : m ∈ pullEarly k tl h t U1 := mem_filter.mpr ⟨mem_univ _, x, hx1, hmx⟩
        rw [heq] at hm1
        obtain ⟨x2, hx2, hmx2⟩ := (mem_filter.mp hm1).2
        have : x = x2 := Option.some.inj (hmx.symm.trans hmx2)
        rwa [this]
      · intro hx2
        obtain ⟨m, hmx⟩ := h2 x hx2
        have hm2 : m ∈ pullEarly k tl h t U2 := mem_filter.mpr ⟨mem_univ _, x, hx2, hmx⟩
        rw [← heq] at hm2
        obtain ⟨x1, hx1, hmx1⟩ := (mem_filter.mp hm2).2
        have : x = x1 := Option.some.inj (hmx.symm.trans hmx1)
        rwa [this]
    have hterm : ∀ U ∈ good,
        sweepMarkers.coeff (c : ℚ) d (pullEarly k tl h t U) * ∏ x ∈ U, P x =
        (if pullEarly k tl h t J ⊆ pullEarly k tl h t U then
          (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).coeff (pullEarly k tl h t U) *
            ∏ m ∈ pullEarly k tl h t U, Pm m
        else 0) := by
      intro U hU
      obtain ⟨hJU, hUall⟩ := (mem_filter.mp hU).2
      have hsub : pullEarly k tl h t J ⊆ pullEarly k tl h t U := fun m hm => by
        obtain ⟨x, hx, hmx⟩ := (mem_filter.mp hm).2
        exact mem_filter.mpr ⟨mem_univ _, x, hJU hx, hmx⟩
      rw [if_pos hsub]
      congr 1
      refine Finset.prod_bij (fun x hx => (hUall x hx).choose) ?_ ?_ ?_ ?_
      · intro x hx; exact mem_filter.mpr ⟨mem_univ _, x, hx, (hUall x hx).choose_spec⟩
      · intro x1 hx1 x2 hx2 heq
        have s1 := (hUall x1 hx1).choose_spec
        have s2 := (hUall x2 hx2).choose_spec
        rw [heq] at s1
        exact Option.some.inj (s1.symm.trans s2)
      · intro m hm
        obtain ⟨x, hx, hmx⟩ := (mem_filter.mp hm).2
        exact ⟨x, hx, earlyBoardOpt_inj t (hUall x hx).choose_spec hmx⟩
      · intro x hx
        dsimp only [Pm]
        rw [(hUall x hx).choose_spec]
    calc ∑ U ∈ good, sweepMarkers.coeff (c : ℚ) d (pullEarly k tl h t U) * ∏ x ∈ U, P x
        = ∑ U ∈ good, if pullEarly k tl h t J ⊆ pullEarly k tl h t U then
            (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).coeff (pullEarly k tl h t U) *
              ∏ m ∈ pullEarly k tl h t U, Pm m else 0 := sum_congr rfl hterm
      _ = ∑ S ∈ good.image (pullEarly k tl h t),
            if pullEarly k tl h t J ⊆ S then
              (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).coeff S * ∏ m ∈ S, Pm m
            else 0 := (sum_image hinj).symm
      _ ≤ ∑ S : Finset RootMarker,
            if pullEarly k tl h t J ⊆ S then
              (activeRoot (fun _ _ => 0) (fun _ _ => le_rfl) c d A rho88).coeff S * ∏ m ∈ S, Pm m
            else 0 := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => ?_
          split_ifs
          · exact mul_nonneg ((activeRoot _ _ c d A rho88).hc S) (prod_nonneg fun m _ => hPm m)
          · exact le_rfl
  · push_neg at hJ
    obtain ⟨x0, hx0J, hx0not⟩ := hJ
    have hzero : Donor.acquire (boardActiveRoot loc t c d A rho88).coeff P J = 0 := by
      unfold Donor.acquire
      refine sum_eq_zero fun U _ => ?_
      split_ifs with hsub
      · have hnot : ¬ ∀ x ∈ U, ∃ m, earlyBoardOpt k tl h t m = some x :=
          fun hall => let ⟨m, hm⟩ := hall x0 (hsub hx0J); hx0not m hm
        simp [boardActiveRoot, hnot]
      · rfl
    rw [hzero]
    exact mul_nonneg (boardActiveRoot loc t c d A rho88).hh
      (prod_nonneg fun x _ => (boardActiveRoot loc t c d A rho88).ha x)

private theorem foldl_max_le (f : ℕ → ℕ) (n j : ℕ) (hj : j < n) :
    f j ≤ (List.range n).foldl (fun acc i => max acc (f i)) 0 := by
  have hgen : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl (fun acc i => max acc (f i)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc i => max acc (f i)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := (ih (max init (f a))).1
      have h2 := (ih (max init (f a))).2
      refine ⟨(le_max_left _ _).trans h1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 b hmem
  exact (hgen (List.range n) 0).2 j (List.mem_range.mpr hj)

/-- Selection bound for ALL 44 roots in `sweepAllRoots`, from `checkTripleSelection tr = true`. -/
theorem sweepRoot_select {k : Fin 3} {tl : Timeline} {h : ℕ}
    (p : Tariff) (r : Ticket) (x : p.History k tl .normal)
    (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) (sp : SweepParams)
    (hsel : checkTripleSelection tr = true)
    (v : Donor.Root (SweepBoard k tl h)) (hv : v ∈ sweepAllRoots (Event.path k r) loc tr)
    (J : Finset (SweepBoard k tl h)) :
    Donor.acquire v.coeff (sweepBoardP p r x tr sp) J ≤
      v.H * ∏ z ∈ J, v.a z := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  have hs44 : s < 44 := List.mem_range.mp hs
  unfold checkTripleSelection at hsel
  simp only [Bool.and_eq_true] at hsel
  obtain ⟨hearly, hlate⟩ := hsel
  unfold sweepRootAt
  split_ifs with hs36 hact
  · -- Early active root (`s < 36`)
    have hck := List.all_eq_true.mp hearly s (List.mem_range.mpr hs36)
    simp only [Bool.and_eq_true] at hck
    obtain ⟨⟨hrmax_eq, _⟩, hrootsel⟩ := hck
    have hrmax : (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).r =
        (List.range 10).foldl (fun m j => max m (tr.P.getD (s + j) 0)) 0 := of_decide_eq_true hrmax_eq
    have hM_pos : 0 < (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).M := by
      have hact_s := checkRootSelection_active_sound hact.1 hact.2 hrootsel
      exact_mod_cast hact_s.1
    have hrIdx : (tr.early.getD s ⟨0, 0, []⟩).rIdx < ratioTable.size := by
      by_contra hge
      have hdef : ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩ = ⟨0, 2, 0, [], [], []⟩ := by
        simp [Array.getD, hge]
      rw [hdef] at hM_pos
      omega
    have hratio := Array.all_iff_forall.mp ratios_ok (tr.early.getD s ⟨0, 0, []⟩).rIdx hrIdx
    have hratio' : checkRatioEntry
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).r
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).d
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).M
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).one
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).rNum
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).rDen = true := by
      simpa [Array.getD, hrIdx] using hratio
    have hdb := of_decide_eq_true (Array.all_iff_forall.mp ratioTable_deg_bounds
      (tr.early.getD s ⟨0, 0, []⟩).rIdx hrIdx)
    have hdb' : 1 ≤ (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).d ∧
        (ratioTable.getD (tr.early.getD s ⟨0, 0, []⟩).rIdx ⟨0, 2, 0, [], [], []⟩).d ≤ 4 := by
      simpa [Array.getD, hrIdx] using hdb
    refine boardActiveRoot_select loc ⟨s, hs36⟩ hdb'.1 hdb'.2 hact.1 hact.2 hratio' hrootsel
      (sweepBoardP p r x tr sp) (sweepBoardP_nonneg p r x tr sp) ?_ J
    intro m z hmz
    unfold earlyBoardOpt at hmz
    split_ifs at hmz with hok
    have eq := Option.some.inj hmz
    rw [← eq]
    unfold sweepBoardP
    have hpl := rawSlot_placed (Event.path k r) (.inl (⟨s, hs36⟩, m)) hok.1
    have hspan : rawSlotDate (.inl (⟨s, hs36⟩, m)) - s < 10 := by
      have := hpl.2.2.1; simp [rawSlotRoot] at this; omega
    have hge : s ≤ rawSlotDate (.inl (⟨s, hs36⟩, m)) := by
      have := hpl.2.1; simp [rawSlotRoot] at this; exact this
    have hle := foldl_max_le (fun j => tr.P.getD (s + j) 0) 10 (rawSlotDate (.inl (⟨s, hs36⟩, m)) - s) hspan
    rw [Nat.add_sub_of_le hge] at hle
    rw [hrmax]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  · -- Early const root (`s < 36`, inactive)
    have hck := List.all_eq_true.mp hearly s (List.mem_range.mpr hs36)
    simp only [Bool.and_eq_true] at hck
    have h1 := checkRootSelection_const_sound hact hck.2
    exact constRoot_select (Board.excess loc) (Board.excess_nn loc) _ h1 _ J
  · -- Late root (`36 ≤ s < 44`)
    have hck := List.all_eq_true.mp hlate (s - 36) (List.mem_range.mpr (by omega))
    simp only [show 36 + (s - 36) = s by omega] at hck
    obtain ⟨hr0, hrle, hbound⟩ := checkLateRoot_sound s (tr.P.getD s 0) (tr.P.getD (s + 1) 0) _ _ hck
    unfold boardLateRoot
    refine lateRoot_select (Board.excess loc) (Board.excess_nn loc) _ _ _ _ _ (by positivity)
      (sweepBoardP p r x tr sp) (sweepBoardP_nonneg p r x tr sp) rfl rfl ?_ ?_ J
    · intro U hU z hz
      obtain ⟨A, _, rfl⟩ := mem_image.mp hU
      obtain ⟨u, _, rfl⟩ := mem_image.mp hz
      unfold lateTipSite
      split_ifs <;> rfl
    · have hPD : sweepBoardP p r x tr sp (Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inl ()), trivial, _⟩) =
          (tr.P.getD s 0 : ℚ) / 2048 := by
        unfold sweepBoardP rawSlotDate; simp [show 36 + (s - 36) = s by omega]
      have hPO : sweepBoardP p r x tr sp (Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inr (.inl ())), trivial, _⟩) =
          (tr.P.getD (s + 1) 0 : ℚ) / 2048 := by
        unfold sweepBoardP rawSlotDate; simp [show 36 + (s - 36) = s by omega]
      rw [hPD, hPO]
      by_cases hs43 : s = 43
      · subst hs43
        simp only [↓reduceIte] at hbound
        have hcomp : Refresh.complete (Event.path k r) 43 = {{(0, (!((Event.path k r).dir 43)).toNat)}} := by
          simp [Refresh.complete]
        have htip_le : ∑ U ∈ (Refresh.complete (Event.path k r) (36 + (43 - 36))).image
              (fun A => A.image (lateTipSite k tl h ⟨43 - 36, by omega⟩)),
              ∏ z ∈ U, sweepBoardP p r x tr sp z ≤
            ((List.range (44 - 43)).foldl (fun m j => max m (tr.P.getD (43 + 2 + j) 0)) 0 : ℚ) / 2048 := by
          simp only [show 36 + (43 - 36) = 43 by decide, hcomp, Finset.image_singleton,
            Finset.sum_singleton, Finset.prod_singleton]
          have hbit : (!((Event.path k r).dir 43)).toNat < 129 ∧ (!((Event.path k r).dir 43)).toNat ≤ 2 ^ 0 := by
            cases (Event.path k r).dir 43 <;> decide
          have hok : (0 : ℕ) < 8 ∧ (!((Event.path k r).dir 43)).toNat < 129 ∧
              36 + (43 - 36) + 2 + 0 ≤ 45 ∧ (!((Event.path k r).dir 43)).toNat ≤ 2 ^ 0 :=
            ⟨by decide, hbit.1, by decide, hbit.2⟩
          simp only [lateTipSite, dif_pos hok, sweepBoardP, rawSlotDate]
          have hle := foldl_max_le (fun j => tr.P.getD (43 + 2 + j) 0) (44 - 43) 0 (by decide)
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
        have : ((tr.P.getD 43 0 : ℚ) + (tr.P.getD 44 0 : ℚ)) / 2048 =
            (tr.P.getD 43 0 : ℚ) / 2048 + (tr.P.getD 44 0 : ℚ) / 2048 := by ring
        linarith
      · simp only [hs43, ↓reduceIte] at hbound
        let rmax := (List.range (44 - s)).foldl (fun m j => max m (tr.P.getD (s + 2 + j) 0)) 0
        have hsmall : (rmax : ℚ) / 2048 ≤ 1 := by
          rw [div_le_iff₀ (by positivity), one_mul]; exact_mod_cast hrle
        have hinj : ∀ A ∈ Refresh.complete (Event.path k r) s,
            Set.InjOn (lateTipSite k tl h ⟨s - 36, by omega⟩) A := by
          intro A hA u1 hu1 u2 hu2 heq
          have hi1 := Refresh.complete_inside hA hu1
          have hi2 := Refresh.complete_inside hA hu2
          have hu1_ok : u1.1 < 8 ∧ u1.2 < 129 ∧ 36 + (s - 36) + 2 + u1.1 ≤ 45 ∧ u1.2 ≤ 2 ^ u1.1 := by
            have h2 : 2 ^ u1.1 ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨by omega, by omega, by omega, hi1.2.1⟩
          have hu2_ok : u2.1 < 8 ∧ u2.2 < 129 ∧ 36 + (s - 36) + 2 + u2.1 ≤ 45 ∧ u2.2 ≤ 2 ^ u2.1 := by
            have h2 : 2 ^ u2.1 ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨by omega, by omega, by omega, hi2.2.1⟩
          simp only [lateTipSite, dif_pos hu1_ok, dif_pos hu2_ok] at heq
          have hsub := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj heq)))
          have hp := Prod.mk.inj (Sum.inr.inj hsub)
          have h2 := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hp.2))
          exact Prod.ext (congrArg Fin.val h2.1) (congrArg Fin.val h2.2)
        have hcap : ∀ A ∈ Refresh.complete (Event.path k r) s, ∀ u ∈ A,
            sweepBoardP p r x tr sp (lateTipSite k tl h ⟨s - 36, by omega⟩ u) ≤ (rmax : ℚ) / 2048 := by
          intro A hA u hu
          have hi := Refresh.complete_inside hA hu
          have hlt44 : u.1 < 44 - s := by
            unfold Refresh.complete at hA
            rw [if_neg hs43] at hA
            have hb := Refresh.branches_inside hA hu
            exact hb.2.1
          have hu_ok : u.1 < 8 ∧ u.2 < 129 ∧ 36 + (s - 36) + 2 + u.1 ≤ 45 ∧ u.2 ≤ 2 ^ u.1 := by
            have h2 : 2 ^ u.1 ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨by omega, by omega, by omega, hi.2.1⟩
          simp only [lateTipSite, dif_pos hu_ok, sweepBoardP, rawSlotDate, show 36 + (s - 36) = s by omega]
          have hle := foldl_max_le (fun j => tr.P.getD (s + 2 + j) 0) (44 - s) u.1 hlt44
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
        have htip_le : ∑ U ∈ (Refresh.complete (Event.path k r) (36 + (s - 36))).image
              (fun A => A.image (lateTipSite k tl h ⟨s - 36, by omega⟩)),
              ∏ z ∈ U, sweepBoardP p r x tr sp z ≤
            (Uniform2752InteriorBandRates.complete (2^88) 2048 (44 - s) rmax : ℚ) / 2^88 := by
          simp only [show 36 + (s - 36) = s by omega]
          exact (Refresh.complete_price (Event.path k r) s (lateTipSite k tl h ⟨s - 36, by omega⟩)
            (sweepBoardP p r x tr sp) ((rmax : ℚ) / 2048) (by positivity) hsmall hinj hcap
            (sweepBoardP_nonneg p r x tr sp)).trans
            (Contacts.EndTree.fee_le (2^88) 2048 (44 - s) rmax (by positivity) (by decide) hr0)
        have : ((tr.P.getD s 0 : ℚ) + (tr.P.getD (s + 1) 0 : ℚ)) / 2048 =
            (tr.P.getD s 0 : ℚ) / 2048 + (tr.P.getD (s + 1) 0 : ℚ) / 2048 := by ring
        linarith
  · omega

/-! ## 6. Incoming price bound (`price`) on `SweepBoard` -/

private theorem basicPrice_eq_basicQ (u q s : ℕ) (hhi : 1024 < u * 2 ^ s) :
    Retained.Local.basicPrice u q s = basicQ u q s := by
  unfold Retained.Local.basicPrice basicQ
  have hnot : ¬ u * 2 ^ s ≤ 1024 := not_le.mpr hhi
  simp only [hnot, ↓reduceIte, Contacts.Fresh.hits]
  congr 1
  push_cast
  ring

/-- Helper: bound the sum over all 44 roots of `∑ x, v.a x * (leg (loc x) ⟨s, s, dst, dst, false⟩).delta`
for any target `(s, dst)` that is either a `normalTarget` (`guard = false`) or a `distant` guard target
(`guard = true`, `s = 44`). -/
theorem sweep_incoming_bound {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (hloc_paid : ∀ b : SweepSlot k, loc (Board.paid b) = sweepOrdinary k w b)
    (tr : TripleCertData) (s dst : ℕ) (guard : Bool) (hs45 : s ≤ 45)
    (hguard_s : guard = true → s = 44)
    (htgt : if guard then Donor.distant w 44 dst else Donor.normalTarget w s dst) :
    let choices : Array (Array ℕ) :=
      Array.ofFn (n := 36) fun t => ((tr.early.getD t.val ⟨0, 0, []⟩).A).toArray
    let x_dag := if guard then evalTransferDAG choices 44 true
                 else if Event.width k * 2 ^ s ≤ 1024 then 0
                 else evalTransferDAG choices s false
    let extra :=
      if guard then
        10 * (choices.getD 35 #[]).getD 7 0 + 4 * (choices.getD 34 #[]).getD 7 0 +
          (choices.getD 33 #[]).getD 7 0
      else
        (if 10 ≤ s then 4 * (choices.getD (s - 10) #[]).getD 7 0 else 0) +
        (if 11 ≤ s then (choices.getD (s - 11) #[]).getD 7 0 else 0)
    ((sweepAllRoots w loc tr).map fun v =>
      ∑ x : SweepBoard k tl h, v.a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta).sum ≤
      ((x_dag + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
  intro choices x_dag extra
  -- Step 1: Every late root (`36 ≤ t < 44`) has `delta = 0` to `(s, dst)` by `normal_min` / `guard_placed_min`!
  have hlate_zero : ∀ t, 36 ≤ t → t < 44 →
      (∑ x : SweepBoard k tl h,
        (sweepRootAt w loc tr t).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta) = 0 := by
    intro t ht36 ht44
    refine sum_eq_zero fun x _ => ?_
    unfold sweepRootAt
    rw [dif_neg (by omega), dif_pos ht44]
    unfold boardLateRoot lateRoot
    dsimp only
    rcases x with (e | ⟨b, hv, hok⟩ | i) | (a | e)
    · exact Empty.elim e
    · cases b with
      | inl _ => simp
      | inr p =>
        split_ifs with hp
        · have hroot : rawSlotRoot (.inr p) = t := by
            simp only [rawSlotRoot]; rw [hp]; omega
          have hpl := rawSlot_placed w (.inr p) hv
          rw [hroot] at hpl
          have hfin : (Retained.Prefix.leg (loc (Board.paid ⟨.inr p, hv, hok⟩))
              (Retained.Prefix.atPoint s dst)).finish = t + (rawSlotDate (.inr p) - t) := by
            rw [hloc_paid]; simp [Retained.Prefix.leg, sweepOrdinary, Retained.Prefix.atPoint]; omega
          have hzero_d : (Retained.Prefix.leg (loc (Board.paid ⟨.inr p, hv, hok⟩))
              (Retained.Prefix.atPoint s dst)).delta = 0 := by
            by_contra hne
            cases guard
            · simp only [Bool.false_eq_true, ↓reduceIte] at htgt
              have h10 := Donor.normal_min w t (rawSlotDate (.inr p) - t) _
                (by rw [hloc_paid]; simpa [Retained.Prefix.leg, sweepOrdinary, Retained.Prefix.atPoint] using hpl.1)
                hfin htgt hne
              simp [Retained.Prefix.leg, Retained.Prefix.atPoint] at h10
              omega
            · simp only [↓reduceIte] at htgt
              have hs44 := hguard_s rfl
              subst hs44
              have h9 := Donor.guard_placed_min w t (rawSlotDate (.inr p) - t) _
                (by rw [hloc_paid]; simpa [Retained.Prefix.leg, sweepOrdinary, Retained.Prefix.atPoint] using hpl.1)
                hfin htgt hne
              simp [Retained.Prefix.leg, Retained.Prefix.atPoint] at h9
              omega
          rw [hzero_d, mul_zero]
        · rw [zero_mul]
    · simp
    · simp
    · exact Empty.elim e
  -- Step 2: Split `List.range 44` into `t < 36` and `36 ≤ t < 44`, and split each early root `t < 36` into:
  --   (a) `D` and `O` (`RootMarker.big 0`, `.big 1`), bounded by `Donor.weighted_pair` (`extra`)
  --   (b) `markerSites` (`m ≠ .big 0, .big 1`), bounded by `Donor.physical_incoming` + `suffixTable_le_evalTransferDAG` (`x_dag`)
  have hsum44 : ((sweepAllRoots w loc tr).map fun v =>
      ∑ x : SweepBoard k tl h, v.a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta).sum =
      ∑ t : Fin 36, ∑ x : SweepBoard k tl h,
        (sweepRootAt w loc tr t.val).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta := by
    unfold sweepAllRoots
    rw [List.map_map, ← Finset.sum_range]
    have hsplit : (range 44) = range 36 ∪ Ico 36 44 := by ext a; simp; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro a ha hb; simp at ha hb; omega)]
    have hz : (∑ t ∈ Ico 36 44, ∑ x : SweepBoard k tl h,
        (sweepRootAt w loc tr t).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta) = 0 :=
      sum_eq_zero fun t ht => hlate_zero t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
    rw [hz, add_zero, Fin.sum_univ_eq_sum_range]
  rw [hsum44]
  -- Bound each early root `t : Fin 36`'s `a x` by `choices[t]` weight!
  let A_big : ℕ → ℚ := fun t => ((choices.getD t #[]).getD 7 0 : ℚ) / (2^23 : ℚ)
  let A_fn : ℕ → ℕ → ℕ → ℚ := fun t i x => weightFn (choices.getD t #[]) i x
  have hAt_le : ∀ (t : Fin 36) (x : SweepBoard k tl h),
      (sweepRootAt w loc tr t.val).a x ≤
        match x with
        | .inl (.inr (.inl ⟨.inl (t', m), _⟩)) =>
          if t' = t then
            if m = .big 0 ∨ m = .big 1 then A_big t.val
            else A_fn t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2
          else 0
        | _ => 0 := by
    intro t x
    unfold sweepRootAt
    rw [dif_pos t.isLt]
    split_ifs with hact
    · rcases x with (e | ⟨b, hv, hok⟩ | i) | (a | e)
      · exact Empty.elim e
      · cases b with
        | inl p =>
          dsimp only [boardActiveRoot]
          by_cases hteq : p.1 = t
          · rw [if_pos hteq, if_pos hteq]
            have hch : choices.getD t.val #[] = ((tr.early.getD t.val ⟨0, 0, []⟩).A).toArray := by
              simp [choices, Array.getD, t.isLt]
            have hget : ∀ idx, ((tr.early.getD t.val ⟨0, 0, []⟩).A).getD idx 0 =
                (choices.getD t.val #[]).getD idx 0 := by
              intro idx; rw [hch]; simp [Array.getD, List.getD]
            by_cases hbig : p.2 = .big 0 ∨ p.2 = .big 1
            · rw [if_pos hbig]
              have hwi : weightIdx (rootMarkerWeight p.2) = 7 := by
                rcases hbig with rfl | rfl <;> rfl
              rw [hwi, hget]; rfl
            · rw [if_neg hbig]
              push_neg at hbig
              have hmw := (earlyMarkerCoord_valid p.2 hbig.1 hbig.2).2.2
              unfold A_fn weightFn
              rw [hmw, hget]
          · rw [if_neg hteq, if_neg hteq]
        | inr _ => exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact Empty.elim e
    · dsimp only [constRoot]
      rcases x with (e | ⟨b, hv, hok⟩ | i) | (a | e)
      · exact Empty.elim e
      · cases b with
        | inl p => dsimp only; split_ifs <;> positivity
        | inr _ => exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact Empty.elim e
  -- Now split the double sum into `(D + O)` sum + `markerSites` sum
  have hsplit_sum :
      (∑ t : Fin 36, ∑ x : SweepBoard k tl h,
        (sweepRootAt w loc tr t.val).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta) ≤
      ((∑ t : Fin 36, A_big t.val * (Donor.legD w t.val s dst).delta) +
       (∑ t : Fin 36, A_big t.val * (Donor.legO w t.val s dst).delta)) +
      (∑ t : Fin 36, ∑ y ∈ Donor.markerSites, A_fn t.val y.1 y.2 * (Donor.markerLeg w t.val (s - t.val) dst y).delta) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hstep1 : (∑ x : SweepBoard k tl h,
        (sweepRootAt w loc tr t.val).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta) ≤
        ∑ m : RootMarker,
          (if m = .big 0 ∨ m = .big 1 then A_big t.val
           else A_fn t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2) *
          (Retained.Prefix.leg (Retained.Prefix.atPoint (rawSlotDate (.inl (t, m))) (rawSlotSite w (.inl (t, m))))
            (Retained.Prefix.atPoint s dst)).delta := by
      -- Only `x = Board.paid ⟨.inl (t, m), ...⟩` contributes!
      let S_t := univ.filter fun x : SweepBoard k tl h => ∃ m : RootMarker, earlyBoardOpt k tl h t m = some x
      have hsub : (∑ x : SweepBoard k tl h,
          (sweepRootAt w loc tr t.val).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta) ≤
          ∑ x ∈ S_t, (match x with
            | .inl (.inr (.inl ⟨.inl (_, m), _⟩)) =>
              if m = .big 0 ∨ m = .big 1 then A_big t.val
              else A_fn t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2
            | _ => 0) * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta := by
        calc (∑ x : SweepBoard k tl h,
              (sweepRootAt w loc tr t.val).a x * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta)
            ≤ ∑ x : SweepBoard k tl h, (match x with
                | .inl (.inr (.inl ⟨.inl (t', m), _⟩)) =>
                  if t' = t then
                    if m = .big 0 ∨ m = .big 1 then A_big t.val
                    else A_fn t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2
                  else 0
                | _ => 0) * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta :=
              sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hAt_le t x) (Donor.Leg.nonneg _)
          _ = ∑ x ∈ S_t, _ := by
              rw [← sum_subset (subset_univ S_t)]
              · refine sum_congr rfl fun x hx => ?_
                obtain ⟨m, hmx⟩ := (mem_filter.mp hx).2
                unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
                rw [← Option.some.inj hmx]; simp [Board.paid]
              · intro x _ hx
                simp only [S_t, mem_filter, mem_univ, true_and, not_exists] at hx
                rcases x with (e | ⟨b, hv, hok⟩ | i) | (a | e)
                · exact Empty.elim e
                · cases b with
                  | inl p =>
                    by_cases hteq : p.1 = t
                    · subst hteq
                      exfalso; apply hx p.2
                      unfold earlyBoardOpt; rw [dif_pos ⟨hv, hok⟩]; rfl
                    · simp [hteq]
                  | inr _ => simp
                · simp
                · simp
                · exact Empty.elim e
      refine hsub.trans ?_
      -- Embed `S_t` into `univ : Finset RootMarker`
      let pull1 : SweepBoard k tl h → RootMarker := fun x =>
        match x with
        | .inl (.inr (.inl ⟨.inl (_, m), _⟩)) => m
        | _ => .big 0
      have hinj1 : Set.InjOn pull1 (↑S_t) := by
        intro x1 hx1 x2 hx2 heq
        obtain ⟨m1, hm1⟩ := (mem_filter.mp hx1).2
        obtain ⟨m2, hm2⟩ := (mem_filter.mp hx2).2
        unfold earlyBoardOpt at hm1 hm2; split_ifs at hm1 hm2 with ok1 ok2
        rw [← Option.some.inj hm1, ← Option.some.inj hm2] at heq ⊢
        simp only [pull1, Board.paid] at heq
        subst heq; rfl
      calc ∑ x ∈ S_t, (match x with
              | .inl (.inr (.inl ⟨.inl (_, m), _⟩)) =>
                if m = .big 0 ∨ m = .big 1 then A_big t.val
                else A_fn t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2
              | _ => 0) * (Retained.Prefix.leg (loc x) (Retained.Prefix.atPoint s dst)).delta
          = ∑ x ∈ S_t,
              (if pull1 x = .big 0 ∨ pull1 x = .big 1 then A_big t.val
               else A_fn t.val (earlyMarkerCoord (pull1 x)).1 (earlyMarkerCoord (pull1 x)).2) *
              (Retained.Prefix.leg (Retained.Prefix.atPoint (rawSlotDate (.inl (t, pull1 x)))
                (rawSlotSite w (.inl (t, pull1 x)))) (Retained.Prefix.atPoint s dst)).delta := by
            refine sum_congr rfl fun x hx => ?_
            obtain ⟨m, hmx⟩ := (mem_filter.mp hx).2
            unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
            rw [← Option.some.inj hmx, hloc_paid]
            rfl
        _ = ∑ m ∈ S_t.image pull1, _ := (sum_image hinj1).symm
        _ ≤ ∑ m : RootMarker, _ :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ =>
              mul_nonneg (by split_ifs <;> positivity) (Donor.Leg.nonneg _)
    refine hstep1.trans (le_of_eq ?_)
    -- Split `∑ m : RootMarker` into `m = .big 0` (`D`), `m = .big 1` (`O`), and the rest (`markerSites`)
    have hD_leg : Retained.Prefix.leg (Retained.Prefix.atPoint (rawSlotDate (.inl (t, .big 0)))
        (rawSlotSite w (.inl (t, .big 0)))) (Retained.Prefix.atPoint s dst) = Donor.legD w t.val s dst := rfl
    have hO_leg : Retained.Prefix.leg (Retained.Prefix.atPoint (rawSlotDate (.inl (t, .big 1)))
        (rawSlotSite w (.inl (t, .big 1)))) (Retained.Prefix.atPoint s dst) = Donor.legO w t.val s dst := rfl
    let rest : Finset RootMarker := univ.filter fun m => m ≠ .big 0 ∧ m ≠ .big 1
    have hpart : (univ : Finset RootMarker) = insert (.big 0) (insert (.big 1) rest) := by
      ext m; simp only [rest, mem_univ, mem_insert, mem_filter, true_and, true_iff]
      tauto
    rw [hpart, sum_insert (by simp [rest]), sum_insert (by simp [rest]), hD_leg, hO_leg]
    simp only [true_or, or_true, ↓reduceIte]
    rw [add_assoc]
    congr 1
    refine Finset.sum_bij (fun m _ => earlyMarkerCoord m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨h0, h1⟩ := (mem_filter.mp hm).2
      have hv := earlyMarkerCoord_valid m h0 h1
      have h2 : 2 ^ (earlyMarkerCoord m).1 ≤ 128 := Nat.pow_le_pow_right (by decide) hv.1
      simp only [Donor.markerSites, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨Nat.zero_le _, hv.1⟩, ⟨Nat.zero_le _, hv.2.1.trans h2⟩⟩, hv.2.1⟩
    · intro m1 hm1 m2 hm2 heq
      exact earlyMarkerCoord_inj m1 m2 (mem_filter.mp hm1).2.1 (mem_filter.mp hm1).2.2
        (mem_filter.mp hm2).2.1 (mem_filter.mp hm2).2.2 heq
    · intro y hy
      simp only [Donor.markerSites, mem_filter, mem_product, mem_Icc] at hy
      obtain ⟨m, h0, h1, hmy⟩ := earlyMarkerCoord_surj ⟨y.1, by omega⟩ ⟨y.2, by omega⟩ hy.2
      exact ⟨m, mem_filter.mpr ⟨mem_univ _, h0, h1⟩, hmy⟩
    · intro m hm
      obtain ⟨h0, h1⟩ := (mem_filter.mp hm).2
      have hnot : ¬ (m = .big 0 ∨ m = .big 1) := by tauto
      rw [if_neg hnot]
      have hdate : rawSlotDate (.inl (t, m)) = t.val + 2 + (earlyMarkerCoord m).1 := by
        cases m with
        | big i => fin_cases i <;> simp_all [rawSlotDate]
        | small i => rfl
      have hsite : rawSlotSite w (.inl (t, m)) =
          Donor.markerSite w t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2 := by
        cases m with
        | big i => fin_cases i <;> simp_all [rawSlotSite]
        | small i => rfl
      rw [hdate, hsite]
      by_cases hts : t.val ≤ s
      · have hleg : Retained.Prefix.leg (Retained.Prefix.atPoint (t.val + 2 + (earlyMarkerCoord m).1)
            (Donor.markerSite w t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2))
            (Retained.Prefix.atPoint s dst) = Donor.markerLeg w t.val (s - t.val) dst (earlyMarkerCoord m) := by
          simp only [Retained.Prefix.leg, Retained.Prefix.atPoint, Donor.markerLeg, Nat.add_sub_of_le hts]
        rw [hleg]
      · have hzero1 : (Retained.Prefix.leg (Retained.Prefix.atPoint (t.val + 2 + (earlyMarkerCoord m).1)
            (Donor.markerSite w t.val (earlyMarkerCoord m).1 (earlyMarkerCoord m).2))
            (Retained.Prefix.atPoint s dst)).delta = 0 := by
          unfold Donor.Leg.delta Donor.Leg.live Retained.Prefix.leg Retained.Prefix.atPoint
          rw [if_neg (by omega)]
        have hzero2 : (Donor.markerLeg w t.val (s - t.val) dst (earlyMarkerCoord m)).delta = 0 := by
          unfold Donor.Leg.delta Donor.Leg.live Donor.markerLeg
          rw [if_neg (by omega)]
        rw [hzero1, hzero2]
  refine hsplit_sum.trans ?_
  -- Step 3: Bound the `D + O` sum via `Donor.weighted_pair`
  have hDO_le :
      (∑ t : Fin 36, A_big t.val * (Donor.legD w t.val s dst).delta) +
      (∑ t : Fin 36, A_big t.val * (Donor.legO w t.val s dst).delta) ≤
      (extra : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
    let AbigLag : ℕ → ℚ := fun lag => if lag ≤ s then A_big (s - lag) else 0
    have hAbig_nn : ∀ lag, 0 ≤ AbigLag lag := fun lag => by dsimp only [AbigLag]; split_ifs <;> positivity
    have hrewD : (∑ t : Fin 36, A_big t.val * (Donor.legD w t.val s dst).delta) =
        ∑ t : Fin 36, AbigLag (Donor.legD w t.val s dst).lag * (Donor.legD w t.val s dst).delta := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h0 : (Donor.legD w t.val s dst).delta = 0
      · simp [h0]
      · have hlt := ((Donor.legD w t.val s dst).support h0).1
        simp only [Donor.legD, Donor.Leg.lag] at hlt ⊢
        simp only [AbigLag, show s - t.val ≤ s by omega, ↓reduceIte, show s - (s - t.val) = t.val by omega]
    have hrewO : (∑ t : Fin 36, A_big t.val * (Donor.legO w t.val s dst).delta) =
        ∑ t : Fin 36, AbigLag ((Donor.legO w t.val s dst).lag + 1) * (Donor.legO w t.val s dst).delta := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h0 : (Donor.legO w t.val s dst).delta = 0
      · simp [h0]
      · have hlt := ((Donor.legO w t.val s dst).support h0).1
        simp only [Donor.legO, Donor.Leg.lag] at hlt ⊢
        simp only [AbigLag, show s - (t.val + 1) + 1 ≤ s by omega, ↓reduceIte,
          show s - (s - (t.val + 1) + 1) = t.val by omega]
    rw [hrewD, hrewO]
    have hwp := Donor.weighted_pair (univ : Finset (Fin 36)) univ
      (fun t => Donor.legD w t.val s dst) (fun t => Donor.legO w t.val s dst)
      guard AbigLag hAbig_nn
      (fun t1 _ t2 _ h1 h2 heq => by
        have l1 := ((Donor.legD w t1.val s dst).support h1).1
        have l2 := ((Donor.legD w t2.val s dst).support h2).1
        simp only [Donor.legD, Donor.Leg.lag] at l1 l2 heq
        exact Fin.ext (by omega))
      (fun t1 _ t2 _ h1 h2 heq => by
        have l1 := ((Donor.legO w t1.val s dst).support h1).1
        have l2 := ((Donor.legO w t2.val s dst).support h2).1
        simp only [Donor.legO, Donor.Leg.lag] at l1 l2 heq
        exact Fin.ext (by omega))
      (fun t _ hne => by
        cases guard
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt ⊢
          have h10 := Donor.normal_min w t.val 0 (Donor.legD w t.val s dst)
            (Donor.placed_D w t.val) rfl htgt hne
          simpa [Donor.legD, Donor.Leg.lag] using h10
        · simp only [↓reduceIte] at htgt ⊢
          have hs44 := hguard_s rfl; subst hs44
          have h9 := Donor.guard_D_min w t.val 44 dst htgt hne
          simpa [Donor.legD, Donor.Leg.lag] using h9)
      (fun t _ hne => by
        cases guard
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt ⊢
          have h10 := Donor.normal_min w t.val 1 (Donor.legO w t.val s dst)
            (Donor.placed_O w t.val) rfl htgt hne
          simp only [Donor.legO, Donor.Leg.lag] at h10 ⊢; omega
        · simp only [↓reduceIte] at htgt ⊢
          have hs44 := hguard_s rfl; subst hs44
          have h8 := Donor.guard_O_min w t.val 44 dst htgt hne
          simpa [Donor.legO, Donor.Leg.lag] using h8)
    refine hwp.trans (le_of_eq ?_)
    cases guard
    · simp only [Bool.false_eq_true, ↓reduceIte, extra, AbigLag, A_big]
      by_cases h10 : 10 ≤ s <;> by_cases h11 : 11 ≤ s <;>
        simp [h10, h11] <;> push_cast <;> ring
    · have hs44 := hguard_s rfl; subst hs44
      simp only [↓reduceIte, extra, AbigLag, A_big]
      norm_num
      push_cast; ring
  -- Step 4: Bound the `markerSites` sum via `Donor.physical_incoming` + `suffixTable_le_evalTransferDAG`
  have hX_le :
      (∑ t : Fin 36, ∑ y ∈ Donor.markerSites, A_fn t.val y.1 y.2 * (Donor.markerLeg w t.val (s - t.val) dst y).delta) ≤
      (x_dag : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
    by_cases hzero_case : guard = false ∧ (Event.width k * 2 ^ s ≤ 1024 ∨ s < 10)
    · -- For `s < 10` (or `u * 2^s ≤ 1024`, which implies `s ≤ 6 < 10`!), `normal_min` says EVERY leg has `delta = 0`!
      have hs10 : s < 10 := by
        rcases hzero_case.2 with hsmall | hlt10
        · have hW : 16 ≤ Event.width k := by fin_cases k <;> decide
          by_contra hge
          have : 2 ^ 10 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
          nlinarith
        · exact hlt10
      have h0 : (∑ t : Fin 36, ∑ y ∈ Donor.markerSites,
          A_fn t.val y.1 y.2 * (Donor.markerLeg w t.val (s - t.val) dst y).delta) = 0 := by
        refine sum_eq_zero fun t _ => sum_eq_zero fun y hy => ?_
        have hd0 : (Donor.markerLeg w t.val (s - t.val) dst y).delta = 0 := by
          by_contra hne
          have hts : t.val ≤ s := by
            have := ((Donor.markerLeg w t.val (s - t.val) dst y).support hne).1
            simp [Donor.markerLeg, Donor.Leg.live] at this; omega
          have hsmall_y : y.2 ≤ 2 ^ y.1 := (mem_filter.mp hy).2
          have hpl := Donor.placed_marker w t.val y.1 y.2 hsmall_y
          rw [hzero_case.1] at htgt
          simp only [Bool.false_eq_true, ↓reduceIte] at htgt
          have h10 := Donor.normal_min w t.val (y.1 + 2) (Donor.markerLeg w t.val (s - t.val) dst y)
            hpl (by simp [Donor.markerLeg]; omega)
            (by simpa [Donor.markerLeg, Nat.add_sub_of_le hts] using htgt) hne
          simp [Donor.markerLeg] at h10
          omega
        rw [hd0, mul_zero]
      rw [h0]
      positivity
    · -- Non-trivial case: `guard = true` (`s = 44`) OR (`guard = false ∧ 1024 < width * 2^s ∧ 10 ≤ s`)
      have hs9 : 9 ≤ s := by
        cases guard
        · push_neg at hzero_case; have := (hzero_case rfl).2; omega
        · have := hguard_s rfl; omega
      have hxdag_eq : x_dag = evalTransferDAG choices s guard := by
        cases guard
        · push_neg at hzero_case
          have hhi := (hzero_case rfl).1
          simp [x_dag, not_le.mpr hhi]
        · have hs44 := hguard_s rfl; subst hs44; rfl
      rw [hxdag_eq]
      -- Get the band residue `z` (`512 ≤ z ≤ 2048` for guard, `1024 ≤ z ≤ 1536` for plain)
      have hband : ∃ z, z < (if guard then 2049 else 1537) ∧
          dst % 2049 = ((w.site (s - 9)).val * 512 + z) % 2049 := by
        cases guard
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt ⊢
          obtain ⟨a, g, hpl, htime, hspan⟩ := htgt
          obtain ⟨z, _, hz_hi, heq⟩ := Donor.placed_band w a g dst (s - 9) hpl (by omega) (by omega)
          exact ⟨z, by omega, heq⟩
        · simp only [↓reduceIte] at htgt ⊢
          have hs44 := hguard_s rfl; subst hs44
          obtain ⟨z, _, hz_hi, heq⟩ := Donor.guard_band w 35 dst htgt
          exact ⟨z, by omega, heq⟩
      obtain ⟨z, hz_hi, hdest⟩ := hband
      -- Match the sum over `t : Fin 36` to `Donor.physical_incoming` with `k_len = min 10 (s - 9)` and `t0 = s - 9 - k_len`
      let k_len := min 10 (s - 9)
      let t0 := s - 9 - k_len
      have htk : t0 + k_len = s - 9 := by omega
      have hdag := SweepTransferSound.suffixTable_le_evalTransferDAG choices s guard z
        (by cases guard; · push_neg at hzero_case; exact (hzero_case rfl).2; · have := hguard_s rfl; omega)
        hs45 hguard_s hz_hi
      have hinc := Donor.physical_incoming w t0 k_len dst z guard
        ((evalTransferDAG choices s guard : ℚ) / ((2048 * 2^23 : ℕ) : ℚ))
        A_fn (fun a i x => weightFn_nonneg ..)
        (by cases guard <;> simp at hz_hi <;> omega)
        (by rwa [htk])
        (fun b hb => by
          have h1 := hdag b hb
          have hrows : Donor.rowsJ (Donor.physicalRows w t0 k_len dst A_fn (fun a i x => weightFn_nonneg ..)) =
              fun n z0 => Donor.markerJ (weightFn (choices.getD (s - n) #[])) n z0 := by
            funext n z0
            unfold Donor.rowsJ Donor.physicalRows Donor.physicalRow Donor.MarkerRow.J
            have heq_a : t0 + k_len + 9 - n = s - n := by omega
            rw [heq_a]
            rfl
          rw [hrows]
          exact h1)
      refine le_trans ?_ hinc
      -- Rewrite the `markerSites` sum over `t : Fin 36` to match `physical_incoming`'s LHS!
      have hterm_zero : ∀ t : Fin 36, (t.val < t0 ∨ (if guard then s - 9 < t.val else s - 10 < t.val)) →
          (∑ y ∈ Donor.markerSites, A_fn t.val y.1 y.2 * (Donor.markerLeg w t.val (s - t.val) dst y).delta) = 0 := by
        intro t hbad
        refine sum_eq_zero fun y hy => ?_
        have hd0 : (Donor.markerLeg w t.val (s - t.val) dst y).delta = 0 := by
          by_contra hne
          have hts : t.val ≤ s := by
            have := ((Donor.markerLeg w t.val (s - t.val) dst y).support hne).1
            simp [Donor.markerLeg, Donor.Leg.live] at this; omega
          rcases hbad with hlo | hhi
          · exact absurd (Donor.marker_cutoff w t.val (s - t.val) dst y hy (by omega)) hne
          · have hsmall_y : y.2 ≤ 2 ^ y.1 := (mem_filter.mp hy).2
            have hpl := Donor.placed_marker w t.val y.1 y.2 hsmall_y
            cases guard
            · simp only [Bool.false_eq_true, ↓reduceIte] at htgt hhi
              have h10 := Donor.normal_min w t.val (y.1 + 2) (Donor.markerLeg w t.val (s - t.val) dst y)
                hpl (by simp [Donor.markerLeg]; omega)
                (by simpa [Donor.markerLeg, Nat.add_sub_of_le hts] using htgt) hne
              simp [Donor.markerLeg] at h10; omega
            · simp only [↓reduceIte] at htgt hhi
              have hs44 := hguard_s rfl; subst hs44
              have h9 := Donor.guard_placed_min w t.val (y.1 + 2) (Donor.markerLeg w t.val (44 - t.val) dst y)
                hpl (by simp [Donor.markerLeg]; omega)
                (by simpa [Donor.markerLeg, Nat.add_sub_of_le hts] using htgt) hne
              simp [Donor.markerLeg] at h9; omega
        rw [hd0, mul_zero]
      -- Each active `t ∈ [t0, s - 10]` corresponds to `i = (s - 10) - t ∈ range k_len`,
      -- and (when `guard = true`) `t = 35 = s - 9` corresponds to `(w 9).cost 9`!
      have hcost_eq : ∀ n, t0 + k_len + 9 - n = s - n := fun n => by omega
      have hsum_range :
          (∑ i ∈ range k_len, (Donor.physicalRows w t0 k_len dst A_fn (fun a i x => weightFn_nonneg ..) (i + 10)).cost (i + 10)) =
          ∑ t ∈ Ico t0 (s - 9), ∑ y ∈ Donor.markerSites, A_fn t y.1 y.2 * (Donor.markerLeg w t (s - t) dst y).delta := by
        refine Finset.sum_bij (fun i _ => s - (i + 10)) ?_ ?_ ?_ ?_
        · intro i hi; have := mem_range.mp hi; simp [mem_Ico]; omega
        · intro i1 hi1 i2 hi2 heq
          have := mem_range.mp hi1; have := mem_range.mp hi2; omega
        · intro t ht; obtain ⟨h1, h2⟩ := mem_Ico.mp ht
          exact ⟨s - 10 - t, mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have := mem_range.mp hi
          unfold Donor.physicalRows
          rw [Donor.physical_cost, hcost_eq (i + 10)]
          have : s - (s - (i + 10)) = i + 10 := by omega
          rw [this]
      rw [hsum_range]
      have hguard_term :
          (if guard then (Donor.physicalRows w t0 k_len dst A_fn (fun a i x => weightFn_nonneg ..) 9).cost 9 else 0) =
          if guard then ∑ y ∈ Donor.markerSites, A_fn 35 y.1 y.2 * (Donor.markerLeg w 35 (44 - 35) dst y).delta else 0 := by
        cases guard
        · rfl
        · have hs44 := hguard_s rfl; subst hs44
          simp only [↓reduceIte, Donor.physicalRows, Donor.physical_cost, hcost_eq 9]
      rw [hguard_term]
      have hfin_eq : (∑ t : Fin 36, ∑ y ∈ Donor.markerSites, A_fn t.val y.1 y.2 * (Donor.markerLeg w t.val (s - t.val) dst y).delta) =
          ∑ t ∈ range 36, ∑ y ∈ Donor.markerSites, A_fn t y.1 y.2 * (Donor.markerLeg w t (s - t) dst y).delta :=
        Fin.sum_univ_eq_sum_range _ 36
      rw [hfin_eq]
      cases guard
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hsub : Ico t0 (s - 9) ⊆ range 36 := fun t ht => mem_range.mpr (by have := mem_Ico.mp ht; omega)
        rw [← sum_subset hsub]
        intro t ht hnot
        exact hterm_zero ⟨t, mem_range.mp ht⟩ (by simp [mem_Ico] at hnot; omega)
      · have hs44 := hguard_s rfl; subst hs44
        simp only [↓reduceIte]
        have h35 : (35 : ℕ) ∉ Ico t0 (44 - 9) := by simp [mem_Ico]
        rw [← sum_insert h35]
        have hsub : insert 35 (Ico t0 (44 - 9)) ⊆ range 36 := by
          intro t ht; simp [mem_Ico] at ht ⊢; omega
        rw [← sum_subset hsub]
        intro t ht hnot
        exact hterm_zero ⟨t, mem_range.mp ht⟩ (by simp [mem_Ico] at hnot; omega)
  have hcomb : (extra : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) + (x_dag : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) =
      ((x_dag + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
    push_cast; ring
  linarith

/-- Master `price` inequality of `Donor.unresolved_bound` for every site `z` on `SweepBoard`. -/
theorem sweepBoard_price {k : Fin 3} {tl : Timeline} {h : ℕ} {q : ℕ}
    (r : Ticket) (sp : SweepParams) (tr : TripleCertData)
    (x : (sweepTariff sp).History k tl .normal)
    (endSite : Fin h → ℕ)
    (hend : ∀ i : Fin h, Donor.distant (Event.path k r) 44 (endSite i))
    (hk : tr.k = k.val) (hq : tr.q = q) (hq46 : 46 ≤ q)
    (hdag : checkTripleTransferDAG tr sp = true)
    (harr_reach : ∀ u : Extras tl .normal,
      1024 < Event.width k * 2 ^ ((sweepTariff sp).runPoint k tl r .normal x (.inr (.inl u))).start)
    (z : SweepBoard k tl h) :
    let p := sweepTariff sp
    let loc := Board.locations x Empty.elim (sweepOrdinary k (Event.path k r)) endSite Empty.elim r
    Board.base k q tr.e Empty.elim loc Empty.elim (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) z +
      ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
        ∑ y : SweepBoard k tl h, v.a y * Board.excess loc y z).sum ≤
      sweepBoardP p r x tr sp z := by
  intro p loc
  have hW_eq : 16 * 2 ^ tr.k = Event.width k := by rw [hk]; rfl
  have hW_gt1 : 1 < Event.width k := by fin_cases k <;> decide
  unfold checkTripleTransferDAG at hdag
  simp only [Bool.and_eq_true] at hdag
  obtain ⟨⟨⟨⟨hokTurns, hokGuard⟩, hokBlockP⟩, _⟩, hokG⟩ := hdag
  have hg_le : tr.g ≤ sp.guard := of_decide_eq_true hokG
  -- Dispatch on the 5 variants of `z : SweepBoard k tl h`
  rcases z with (e | b | i) | (a | e)
  · exact Empty.elim e
  · -- Case 1: `z = Board.paid b` (`ordinary` marker at `s = rawSlotDate b.1`, `1024 < width * 2^s`)
    set s := rawSlotDate b.1
    set dst := rawSlotSite (Event.path k r) b.1
    have hhi : 1024 < Event.width k * 2 ^ s := b.2.2
    have hpl := rawSlot_placed (Event.path k r) b.1 b.2.1
    have hs45 : s ≤ 45 := hpl.2.2.2
    have hloc_z : loc (Board.paid b) = Retained.Prefix.atPoint s dst := rfl
    have hbase : Board.base k q tr.e Empty.elim loc Empty.elim
        (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) (Board.paid b) =
        basicQ (Event.width k) q s / 2048 +
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) / 2048 := by
      have hscale : Retained.Prefix.scale (Retained.Prefix.atPoint s dst) = 2048 := by
        simp [Retained.Prefix.scale, Retained.Prefix.atPoint]
      have hexit : (Retained.Local.exitPrice (Event.width k) tr.e s false : ℚ) =
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) := by
        unfold Retained.Local.exitPrice
        by_cases h11 : 11 ≤ s <;> by_cases h16 : Event.width k = 16 ∧ s ≤ 14 <;> simp_all
      unfold Board.base Board.basic Board.deduction
      simp only [hloc_z, Retained.Prefix.atPoint, Bool.false_eq_true, ↓reduceIte,
        isGuard, Sum.elim_inr, Sum.elim_inl, Nat.cast_zero, sub_zero,
        Fintype.sum_empty, add_zero, hscale, basicPrice_eq_basicQ _ _ _ hhi, hexit]
      have hnn : 0 ≤ (basicQ (Event.width k) q s +
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) / 2048 := by
        apply div_nonneg (add_nonneg _ (by positivity)) (by positivity)
        unfold basicQ; split_ifs; · exact le_rfl; · positivity
      rw [max_eq_right hnn, add_div]
    have hexcess_eq : ∀ y, Board.excess loc y (Board.paid b) =
        (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta := by
      intro y; unfold Board.excess; simp [hloc_z, Retained.Prefix.atPoint]
    simp_rw [hexcess_eq]
    have hinc := sweep_incoming_bound (Event.path k r) loc (fun _ => rfl) tr s dst false hs45
      (fun h => by contradiction) (by simpa using rawSlot_normalTarget (Event.path k r) b.1 b.2.1)
    have hturn := List.all_eq_true.mp hokTurns s (List.mem_range.mpr (by omega))
    rw [hW_eq, hq] at hturn
    have hnot : ¬ Event.width k * 2 ^ s ≤ 1024 := not_le.mpr hhi
    simp only [hnot, ↓reduceIte] at hturn hinc
    have hsound := checkTurnPrice_sound hW_gt1 hhi hturn
    rw [hbase]
    unfold sweepBoardP
    linarith
  · -- Case 2: `z = Board.sink (.inl i)` (guard endpoint at turn `44`)
    set dst := endSite i
    have hloc_z : loc (Board.sink (.inl i)) = Retained.Prefix.atPoint 44 dst := rfl
    have hhi : 1024 < Event.width k * 2 ^ 44 := by
      have : 2 ^ 44 > 1024 := by decide
      nlinarith
    have hbase : Board.base k q tr.e Empty.elim loc Empty.elim
        (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) (Board.sink (.inl i)) =
        basicQ (Event.width k) q 44 / 2048 + (3 * tr.e : ℚ) / 2048 := by
      have hscale : Retained.Prefix.scale (Retained.Prefix.atPoint 44 dst) = 2048 := by
        simp [Retained.Prefix.scale, Retained.Prefix.atPoint]
      unfold Board.base Board.basic Board.deduction
      simp only [Board.sink, Sum.elim_inl, hloc_z, Retained.Prefix.atPoint, Bool.false_eq_true, ↓reduceIte,
        isGuard, Sum.elim_inr, Nat.cast_zero, sub_zero, Fintype.sum_empty, add_zero, hscale,
        basicPrice_eq_basicQ _ _ _ hhi, Retained.Local.exitPrice, Nat.cast_mul, Nat.cast_ofNat]
      have hnn : 0 ≤ (basicQ (Event.width k) q 44 + 3 * (tr.e : ℚ)) / 2048 := by
        apply div_nonneg (add_nonneg _ (by positivity)) (by positivity)
        unfold basicQ; split_ifs; · exact le_rfl; · positivity
      rw [max_eq_right hnn, add_div]
    have hexcess_eq : ∀ y, Board.excess loc y (Board.sink (.inl i)) =
        (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint 44 dst)).delta := by
      intro y; unfold Board.excess; simp [Board.sink, hloc_z, Retained.Prefix.atPoint]
    simp_rw [hexcess_eq]
    have hinc := sweep_incoming_bound (Event.path k r) loc (fun _ => rfl) tr 44 dst true (by omega)
      (fun _ => rfl) (by simpa using hend i)
    rw [hW_eq, hq] at hokGuard
    have hsound := checkGuardPrice_sound hW_gt1 hokGuard
    rw [hbase]
    unfold sweepBoardP
    have hgq : (tr.g : ℚ) / 2048 ≤ (sp.guard : ℚ) / 2048 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hg_le) (by positivity)
    linarith
  · -- Case 3: `z = Board.sink (.inr (.inl a))` (central run `a : Runs tl .normal`)
    rcases a with a | a | a
    · -- Incoming entry run (`continued = true`): `base = runRate`, `excess = 0`!
      have hcont : (loc (Board.sink (.inr (.inl (.inl a))))).continued = true := rfl
      have hbase : Board.base k q tr.e Empty.elim loc Empty.elim
          (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) (Board.sink (.inr (.inl (.inl a)))) =
          Board.runRate r x (p.rates k).law (.inl a) := by
        unfold Board.base
        rw [if_pos hcont]
        exact (Board.continued_rate r x (p.rates k).law (.inl a) hcont).symm
      have hzero : ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
          ∑ y : SweepBoard k tl h, v.a y * Board.excess loc y (Board.sink (.inr (.inl (.inl a))))).sum = 0 := by
        refine List.sum_eq_zero fun val hval => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hval
        refine sum_eq_zero fun y _ => ?_
        unfold Board.excess; rw [if_pos hcont, mul_zero]
      rw [hbase, hzero, add_zero]
      rfl
    · -- Arrival run `a : Extras tl .normal` (`continued = false`, `start = s`, `src = siteA w s`)
      set pt := p.runPoint k tl r .normal x (.inr (.inl a))
      set s := pt.start
      set dst := pt.src
      have hcont : pt.continued = false := rfl
      have hhi : 1024 < Event.width k * 2 ^ s := harr_reach a
      have htimes := p.run_times k tl r .normal x (.inr (.inl a))
      have hs45 : s ≤ 45 := by have := htimes.2.1; have := htimes.2.2; omega
      have hblock_s : 4 * a.1.val ≤ s ∧ s < 4 * a.1.val + 4 := by
        have hlo := htimes.1
        have hlt := htimes.2.1
        have hup := htimes.2.2
        -- `pt = p.extraPoint k tl r .normal x a = Rank.incomingInterval ...`
        exact ⟨hlo, by omega⟩
      -- Note `dst = Donor.siteA (Event.path k r) s`, so `normalTarget (Event.path k r) s dst` holds!
      have hsrc_eq : dst = Donor.siteA (Event.path k r) s := by
        -- `Rank.incomingInterval` starts at `siteA w s`!
        unfold dst pt Tariff.runPoint Sum.elim Tariff.extraPoint FirstCover.Rank.incomingInterval
        rfl
      have htgt : Donor.normalTarget (Event.path k r) s dst := by
        rw [hsrc_eq]
        exact ⟨s, 0, Donor.placed_A (Event.path k r) s, by omega, by omega⟩
      -- Factor out `1 / 2^(pt.finish - pt.start)` from BOTH `Board.base` and `Board.excess`!
      set dur := pt.finish - pt.start
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ dur := by positivity
      have hscale : Retained.Prefix.scale pt = 2048 * (2 : ℚ) ^ dur := rfl
      have hinc := sweep_incoming_bound (Event.path k r) loc (fun _ => rfl) tr s dst false hs45
        (fun h => by contradiction) (by simpa using htgt)
      have hturn := List.all_eq_true.mp hokTurns s (List.mem_range.mpr (by omega))
      rw [hW_eq, hq] at hturn
      have hnot : ¬ Event.width k * 2 ^ s ≤ 1024 := not_le.mpr hhi
      simp only [hnot, ↓reduceIte] at hturn hinc
      have hsound := checkTurnPrice_sound hW_gt1 hhi hturn
      -- Block price bound: `tr.P.getD s 0 ≤ sp.P.getD a.1.val 0 = ((p.rates k).law a.1).price ...`
      have hP_le_block : tr.P.getD s 0 ≤ ((p.rates k).law a.1).price (tl.state a.1.castSucc).2 := by
        have hbp := of_decide_eq_true (List.all_eq_true.mp hokBlockP a.1.val (List.mem_range.mpr a.1.isLt))
        have hlaw_eq : ((p.rates k).law a.1).price (tl.state a.1.castSucc).2 = sp.pAt a.1 :=
          sweepTariff_blockPrice sp a.1 _
        rw [hlaw_eq, SweepParams.pAt]
        have hs_cases : s = 4 * a.1.val ∨ s = 4 * a.1.val + 1 ∨ s = 4 * a.1.val + 2 ∨ s = 4 * a.1.val + 3 := by omega
        rcases hs_cases with h | h | h | h <;> rw [h]
        · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hbp
        · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hbp
        · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hbp
        · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hbp
      have hrun_eq := Board.extra_scale r x (p.rates k).law a
      change Board.base k q tr.e Empty.elim loc Empty.elim
          (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) (Board.sink (.inr (.inl (.inr (.inl a))))) +
          ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
            ∑ y : SweepBoard k tl h, v.a y * Board.excess loc y (Board.sink (.inr (.inl (.inr (.inl a)))))).sum ≤
          Board.runRate r x (p.rates k).law (.inr (.inl a))
      rw [hrun_eq, hscale]
      -- Pull `1 / 2^dur` out of `Board.excess`
      have hexcess_eq : ∀ y, Board.excess loc y (Board.sink (.inr (.inl (.inr (.inl a))))) =
          (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta / (2 : ℚ) ^ dur := by
        intro y
        unfold Board.excess
        change (if pt.continued then 0 else (Retained.Prefix.leg (loc y) pt).delta / (2 : ℚ) ^ dur) = _
        rw [if_neg (by rw [hcont]; decide)]
        rfl
      simp_rw [hexcess_eq]
      have hsum_div : ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
          ∑ y : SweepBoard k tl h, v.a y * ((Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta / (2 : ℚ) ^ dur)).sum =
          ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
            ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum / (2 : ℚ) ^ dur := by
        have h1 : ∀ l : List (Donor.Root (SweepBoard k tl h)),
            (l.map fun v => ∑ y, v.a y * ((Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta / (2 : ℚ) ^ dur)).sum =
            (l.map fun v => ∑ y, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum / (2 : ℚ) ^ dur := by
          intro l
          induction l with
          | nil => simp
          | cons v vs ih =>
            simp only [List.map_cons, List.sum_cons, ih, ← add_div]
            congr 1
            rw [sum_div]
            refine sum_congr rfl fun y _ => by ring
        exact h1 _
      rw [hsum_div]
      -- Now bound `Board.base` + `incoming / 2^dur ≤ ((law.price - runRank : ℕ) : ℚ) / (2048 * 2^dur)`
      set rk := Reads.runRank tl .normal (p.runPoint k tl r .normal x) a
      have hexit : (Retained.Local.exitPrice (Event.width k) tr.e s false : ℚ) =
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) := by
        unfold Retained.Local.exitPrice
        by_cases h11 : 11 ≤ s <;> by_cases h16 : Event.width k = 16 ∧ s ≤ 14 <;> simp_all
      have hbase_le : Board.base k q tr.e Empty.elim loc Empty.elim
          (Reads.runRank tl .normal (p.runPoint k tl r .normal x)) (Board.sink (.inr (.inl (.inr (.inl a))))) ≤
          max 0 ((basicQ (Event.width k) q s - (rk : ℚ) +
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) /
            (2048 * (2 : ℚ) ^ dur)) := by
        unfold Board.base Board.basic
        change (if pt.continued then _ else _) ≤ _
        rw [if_neg (by rw [hcont]; decide)]
        simp only [Board.sink, Sum.elim_inr, Fintype.sum_empty, add_zero, hscale,
          basicPrice_eq_basicQ _ _ _ hhi, hexit]
        exact le_rfl
      have hinc_tot : ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
          ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum ≤
          (tr.P.getD s 0 : ℚ) / 2048 - basicQ (Event.width k) q s / 2048 -
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) / 2048 := by
        linarith
      have hinc_le_P : ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
          ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum ≤
          (tr.P.getD s 0 : ℚ) / 2048 := by
        have hb0 : 0 ≤ basicQ (Event.width k) q s := by
          unfold basicQ; split_ifs; · exact le_rfl; · positivity
        linarith [show (0 : ℚ) ≤ (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) / 2048 by positivity]
      -- `rk ≤ (runGroup tl .normal a.1).card ≤ (tl.state a.1.castSucc).1.val + (tl.arrivals a.1).val ≤ 29 + 14 = 43 < 46 ≤ q ≤ basicQ`
      have hrk_le_44 : rk ≤ 44 := by
        unfold rk Reads.runRank
        have hsub : Reads.beforeSet (Reads.localKey (fun z => Reads.priority (p.runPoint k tl r .normal x z)))
            (Reads.runGroup tl .normal a.1) (.inr (.inl a)) ⊆ Reads.runGroup tl .normal a.1 :=
          filter_subset _ _
        refine (card_le_card hsub).trans ?_
        unfold Reads.runGroup
        refine (card_union_le _ _).trans ?_
        have h1 : (univ.image fun j : Fin (tl.state a.1.castSucc).1.val =>
            (Sum.inl ⟨a.1, j⟩ : Runs tl .normal)).card ≤ (tl.state a.1.castSucc).1.val := by
          exact card_image_le.trans (by simp)
        have h2 : (univ.image fun j : Fin ((tl.arrivals a.1).val - must (compulsory .normal a.1)) =>
            (Sum.inr (.inl ⟨a.1, j⟩) : Runs tl .normal)).card ≤ (tl.arrivals a.1).val := by
          exact card_image_le.trans (by simp; omega)
        have h3 : (tl.state a.1.castSucc).1.val < 30 := (tl.state a.1.castSucc).1.isLt
        have h4 : (tl.arrivals a.1).val < 15 := (tl.arrivals a.1).isLt
        omega
      have hbasic_ge_q : (q : ℚ) ≤ basicQ (Event.width k) q s := by
        unfold basicQ
        rw [if_neg hnot]
        exact le_max_left _ _
      have hrk_le_basic : (rk : ℚ) ≤ basicQ (Event.width k) q s :=
        le_trans (by exact_mod_cast (by omega : rk ≤ q)) hbasic_ge_q
      have hnum_nn : 0 ≤ basicQ (Event.width k) q s - (rk : ℚ) +
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) := by
        have : (0 : ℚ) ≤ (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) := by
          positivity
        linarith
      have hmax_eq : max 0 ((basicQ (Event.width k) q s - (rk : ℚ) +
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) /
          (2048 * (2 : ℚ) ^ dur)) =
          (basicQ (Event.width k) q s - (rk : ℚ) +
          (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) /
          (2048 * (2 : ℚ) ^ dur) :=
        max_eq_right (div_nonneg hnum_nn (by positivity))
      rw [hmax_eq] at hbase_le
      have hrk_le_P : (rk : ℚ) ≤ (tr.P.getD s 0 : ℚ) := by
        have hex0 : (0 : ℚ) ≤ (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ) / 2048 := by
          positivity
        have hinc0 : (0 : ℚ) ≤ ((evalTransferDAG _ s false + _ : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
          positivity
        have hq1 : basicQ (Event.width k) q s / 2048 ≤ (tr.P.getD s 0 : ℚ) / 2048 := by linarith
        linarith
      have hrk_le_law : rk ≤ ((p.rates k).law a.1).price (tl.state a.1.castSucc).2 := by
        have hrk_le_Pn : rk ≤ tr.P.getD s 0 := by exact_mod_cast hrk_le_P
        exact hrk_le_Pn.trans hP_le_block
      have hcast_sub : ((((p.rates k).law a.1).price (tl.state a.1.castSucc).2 - rk : ℕ) : ℚ) =
          (((p.rates k).law a.1).price (tl.state a.1.castSucc).2 : ℚ) - (rk : ℚ) :=
        Nat.cast_sub hrk_le_law
      rw [hcast_sub]
      have hPlaw : (tr.P.getD s 0 : ℚ) ≤ (((p.rates k).law a.1).price (tl.state a.1.castSucc).2 : ℚ) :=
        Nat.cast_le.mpr hP_le_block
      have hdiv_step :
          (basicQ (Event.width k) q s - (rk : ℚ) +
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) /
            (2048 * (2 : ℚ) ^ dur) +
          ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
            ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum /
            (2 : ℚ) ^ dur ≤
          ((tr.P.getD s 0 : ℚ) - (rk : ℚ)) / (2048 * (2 : ℚ) ^ dur) := by
        have h1 : (basicQ (Event.width k) q s - (rk : ℚ) +
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) / 2048 +
            ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
              ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum ≤
            ((tr.P.getD s 0 : ℚ) - (rk : ℚ)) / 2048 := by
          linarith
        have h2 := div_le_div_of_nonneg_right h1 hpow_pos.le
        have hl : ((basicQ (Event.width k) q s - (rk : ℚ) +
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) / 2048 +
            ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
              ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum) / (2 : ℚ) ^ dur =
            (basicQ (Event.width k) q s - (rk : ℚ) +
            (((if 11 ≤ s then tr.e else 0) + (if Event.width k = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0) : ℕ) : ℚ)) / (2048 * (2 : ℚ) ^ dur) +
            ((sweepAllRoots (Event.path k r) loc tr).map fun v =>
              ∑ y : SweepBoard k tl h, v.a y * (Retained.Prefix.leg (loc y) (Retained.Prefix.atPoint s dst)).delta).sum / (2 : ℚ) ^ dur := by
          ring
        have hr : (((tr.P.getD s 0 : ℚ) - (rk : ℚ)) / 2048) / (2 : ℚ) ^ dur =
            ((tr.P.getD s 0 : ℚ) - (rk : ℚ)) / (2048 * (2 : ℚ) ^ dur) := by ring
        rw [hl, hr] at h2
        exact h2
      have hPlaw_div : ((tr.P.getD s 0 : ℚ) - (rk : ℚ)) / (2048 * (2 : ℚ) ^ dur) ≤
          ((((p.rates k).law a.1).price (tl.state a.1.castSucc).2 : ℚ) - (rk : ℚ)) / (2048 * (2 : ℚ) ^ dur) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    · -- `Fixed .normal` is empty!
      exact (FirstCover.Cases.normal_no_fixed a).elim
  · exact Empty.elim e

end
#print axioms earlyMarkerCoord_valid
#print axioms earlyMarkerCoord_inj
#print axioms earlyMarkerCoord_surj
#print axioms grid_segment_card
#print axioms placed_unreachable
#print axioms sweepRoot_select
#print axioms sweepBoard_price
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepBoardPrice
