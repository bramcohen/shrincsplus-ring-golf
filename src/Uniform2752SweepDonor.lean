import Uniform2752SweepRetained
import Uniform2752SweepTransportCap
import Uniform2752SweepBoardPrice
import Uniform2752LargeFirstAllowance
import Uniform2752LargeFirstReadStaticSites
import Uniform2752LargeFirstReadRowTests

/-!
# Unconditional closure of Heavy `3.1.2` (`SweepCapAll`)

Combines `Uniform2752SweepTransportCap`, `Uniform2752SweepBoardPrice`,
`FirstCover.Tariff.{Census,Records,allowance_of_names,net_total,row_lift}`,
`FirstCover.Tariff.Board.sink_budget`, and `Donor.{mass_cover,covered_of_order,flat_le,unresolved_bound}`
to prove `sweepCapAll_closed : SweepCapAll` unconditionally (no placeholders, no new axioms).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonor
open Finset Contacts Paths Batch MiddleBand SweepMatrix SweepDirected SweepTransport
open SweepTransportCap SweepBoardPrice LargePort.Donor LargePort.SweepSelection
open LargePort.SweepSelectionCert LargePort.SweepSelectionSound
open LargePort.SweepTransferGraph LargePort.SweepTransferSound
open LargePort.SweepDonorRoots LargePort.SweepDonorActive
open FirstCover FirstCover.Tariff FirstCover.Refresh FirstCover.UnionLaw
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## 1. Certificate metadata (`tr.k, tr.q, tr.e`) -/

def endpoint8 (j : Fin 8) : ℕ :=
  [1, 2, 3, 5, 8, 13, 20, 29].getD j.val 1

private theorem certs16_meta :
    (List.range 23).all (fun r =>
      (List.range 8).all fun j =>
        let tr := (SweepDonorCert16.rowCerts r).getD j ⟨0, 46, 4, 1, [], 0, [], []⟩
        decide (tr.k = 0 ∧ tr.q = 46 + r ∧ tr.e = [1, 2, 3, 5, 8, 13, 20, 29].getD j 1)) = true := by
  decide +kernel

private theorem certs32_meta :
    (List.range 27).all (fun r =>
      (List.range 8).all fun j =>
        let tr := (SweepDonorCert32.rowCerts r).getD j ⟨0, 46, 4, 1, [], 0, [], []⟩
        decide (tr.k = 1 ∧ tr.q = 46 + r ∧ tr.e = [1, 2, 3, 5, 8, 13, 20, 29].getD j 1)) = true := by
  decide +kernel

private theorem certs64_meta :
    (List.range 28).all (fun r =>
      (List.range 8).all fun j =>
        let tr := (SweepDonorCert64.rowCerts r).getD j ⟨0, 46, 4, 1, [], 0, [], []⟩
        decide (tr.k = 2 ∧ tr.q = 46 + r ∧ tr.e = [1, 2, 3, 5, 8, 13, 20, 29].getD j 1)) = true := by
  decide +kernel

theorem sweep_donor_meta (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) (j : Fin 8) :
    let tr := (sweepRowCerts k q).getD j.val ⟨0, 46, 4, 1, [], 0, [], []⟩
    tr.k = k.val ∧ tr.q = q ∧ tr.e = endpoint8 j := by
  fin_cases k
  · have hcut : edgeCut 0 = 69 := by decide +kernel
    have h1 := List.all_eq_true.mp certs16_meta (q - 46) (List.mem_range.mpr (by omega))
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt))
    simpa [sweepRowCerts, endpoint8, show 46 + (q - 46) = q by omega] using h2
  · have hcut : edgeCut 1 = 73 := by decide +kernel
    have h1 := List.all_eq_true.mp certs32_meta (q - 46) (List.mem_range.mpr (by omega))
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt))
    simpa [sweepRowCerts, endpoint8, show 46 + (q - 46) = q by omega] using h2
  · have hcut : edgeCut 2 = 74 := by decide +kernel
    have h1 := List.all_eq_true.mp certs64_meta (q - 46) (List.mem_range.mpr (by omega))
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt))
    simpa [sweepRowCerts, endpoint8, show 46 + (q - 46) = q by omega] using h2

/-! ## 2. Geometric separation: `rawSlotSite ≠ arrivalSite` and `rawSlotSite ≠ guardSource` -/

private theorem mod2049_add_ne {base d1 d2 : ℕ} (h1 : d1 < 2049) (h2 : d2 < 2049) (hne : d1 ≠ d2) :
    (base + d1) % 2049 ≠ (base + d2) % 2049 := by
  intro heq
  have hmod : d1 ≡ d2 [MOD 2049] := Nat.ModEq.add_left_cancel' base heq
  exact hne (by simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmod)

private theorem path_site_step_decomp (w : Path) (t i : ℕ) :
    (w.site (t + 2 + i)).val ≡
      (w.site t).val * 2 ^ (i + 2) + (w.dir t).toNat * 2 ^ (i + 1) +
        Donor.bitWord w (t + 1) (i + 1) [MOD 2049] := by
  have h1 : (w.site (t + 1)).val ≡ 2 * (w.site t).val + (w.dir t).toNat [MOD 2049] := by
    rw [w.follows]; exact Nat.mod_mod _ _
  have h2 : (w.site (t + 2 + i)).val ≡
      (w.site (t + 1)).val * 2 ^ (i + 1) + Donor.bitWord w (t + 1) (i + 1) [MOD 2049] := by
    have := Donor.position w (t + 1) (i + 1)
    rw [show t + 1 + (i + 1) = t + 2 + i by omega] at this
    unfold Nat.ModEq; rw [this, Nat.mod_mod]
  refine h2.trans (((h1.mul_right (2 ^ (i + 1))).add_right _).trans (Nat.ModEq.of_eq ?_))
  rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
  ring

private theorem siteO_ne_arrivalSite (w : Path) (t : ℕ) :
    Donor.siteO w t ≠ FirstCover.Rank.arrivalSite w (t + 1) := by
  unfold Donor.siteO FirstCover.Rank.arrivalSite
  have hpos : (w.site (t + 1)).val = (2 * (w.site t).val + (w.dir t).toNat) % 2049 := by
    rw [w.follows]; rfl
  rw [hpos, Nat.add_mod ((2 * (w.site t).val + (w.dir t).toNat) % 2049 + 1024),
    Nat.add_mod ((2 * (w.site t).val + (w.dir t).toNat) % 2049), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mod]
  have h1 : 2 * (w.site t).val + 1024 + 2 * (!(w.dir t)).toNat =
      (2 * (w.site t).val + 1024) + (2 * (!(w.dir t)).toNat) := by ring
  have h2 : 2 * (w.site t).val + (w.dir t).toNat + 1024 + (w.dir (t + 1)).toNat =
      (2 * (w.site t).val + 1024) + ((w.dir t).toNat + (w.dir (t + 1)).toNat) := by ring
  rw [h1, h2]
  apply mod2049_add_ne
  · cases w.dir t <;> decide
  · cases w.dir t <;> cases w.dir (t + 1) <;> decide
  · cases w.dir t <;> cases w.dir (t + 1) <;> decide

private theorem markerSite_ne_arrivalSite (w : Path) (t i x : ℕ) (hi : i ≤ 7) (hx : x ≤ 2 ^ i) :
    Donor.markerSite w t i x ≠ FirstCover.Rank.arrivalSite w (t + 2 + i) := by
  intro heq
  have hpow : 2 ^ i ≤ 128 := Nat.pow_le_pow_right (by decide) hi
  have hbw : Donor.bitWord w (t + 1) (i + 1) < 2 ^ (i + 1) := Donor.small _ _
  have hd : (w.dir (t + 2 + i)).toNat ≤ 1 := by cases w.dir (t + 2 + i) <;> decide
  have hm : Donor.markerSite w t i x ≡
      (w.site t).val * 2 ^ (i + 2) + 1024 + ((if w.dir t = false then 3 else 0) * 2 ^ i + x) [MOD 2049] := by
    have hch : Donor.outerChild w t ≡ 4 * (w.site t).val + (if w.dir t = false then 3 else 0) [MOD 2049] :=
      Nat.mod_mod _ _
    have h1 : Donor.markerSite w t i x ≡ Donor.outerChild w t * 2 ^ i + 1024 + x [MOD 2049] :=
      Nat.mod_mod _ _
    refine h1.trans ((((hch.mul_right (2 ^ i)).add_right 1024).add_right x).trans (Nat.ModEq.of_eq ?_))
    rw [show i + 2 = i + 2 by rfl, pow_add]; ring
  have ha : FirstCover.Rank.arrivalSite w (t + 2 + i) ≡
      (w.site t).val * 2 ^ (i + 2) + 1024 +
        ((w.dir t).toNat * 2 ^ (i + 1) + Donor.bitWord w (t + 1) (i + 1) + (w.dir (t + 2 + i)).toNat) [MOD 2049] := by
    have h1 : FirstCover.Rank.arrivalSite w (t + 2 + i) ≡
        (w.site (t + 2 + i)).val + 1024 + (w.dir (t + 2 + i)).toNat [MOD 2049] := Nat.mod_mod _ _
    refine h1.trans ((((path_site_step_decomp w t i).add_right 1024).add_right _).trans (Nat.ModEq.of_eq ?_))
    ring
  have hmod : (if w.dir t = false then 3 else 0) * 2 ^ i + x ≡
      (w.dir t).toNat * 2 ^ (i + 1) + Donor.bitWord w (t + 1) (i + 1) + (w.dir (t + 2 + i)).toNat [MOD 2049] :=
    Nat.ModEq.add_left_cancel' ((w.site t).val * 2 ^ (i + 2) + 1024) (hm.symm.trans ((Nat.ModEq.of_eq heq).trans ha))
  unfold Nat.ModEq at hmod
  rw [pow_succ] at hbw hmod
  cases hb : w.dir t <;> simp only [hb, Bool.toNat_false, Bool.toNat_true, if_true, Bool.true_eq_false,
    if_false, zero_mul, one_mul, zero_add] at hmod <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod <;> omega

theorem rawSlot_ne_arrivalSite (w : Path) (b : RawSweepSlot) (hv : rawSlotValid b) :
    rawSlotSite w b ≠ FirstCover.Rank.arrivalSite w (rawSlotDate b) := by
  rcases b with ⟨t, m⟩ | ⟨s, u⟩
  · cases m with
    | big i =>
      fin_cases i
      · unfold rawSlotSite rawSlotDate Donor.siteD FirstCover.Rank.arrivalSite
        apply mod2049_add_ne (by cases w.dir t.val <;> decide) (by cases w.dir t.val <;> decide)
        cases w.dir t.val <;> decide
      · exact siteO_ne_arrivalSite w t.val
      · have hv' := earlyMarkerCoord_valid (.big 2) (by decide) (by decide)
        exact markerSite_ne_arrivalSite w t.val _ _ hv'.1 hv'.2.1
      · have hv' := earlyMarkerCoord_valid (.big 3) (by decide) (by decide)
        exact markerSite_ne_arrivalSite w t.val _ _ hv'.1 hv'.2.1
      · have hv' := earlyMarkerCoord_valid (.big 4) (by decide) (by decide)
        exact markerSite_ne_arrivalSite w t.val _ _ hv'.1 hv'.2.1
    | small i =>
      have hv' := earlyMarkerCoord_valid (.small i) (by decide) (by decide)
      exact markerSite_ne_arrivalSite w t.val _ _ hv'.1 hv'.2.1
  · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩
    · unfold rawSlotSite rawSlotDate Donor.siteD FirstCover.Rank.arrivalSite
      apply mod2049_add_ne (by cases w.dir (36 + s.val) <;> decide) (by cases w.dir (36 + s.val) <;> decide)
      cases w.dir (36 + s.val) <;> decide
    · exact siteO_ne_arrivalSite w (36 + s.val)
    · exact markerSite_ne_arrivalSite w (36 + s.val) i.val x.val (by omega) hv.2

/-- Every valid `RawSweepSlot` at date `44` is strictly disjoint from all 6 guard offsets! -/
theorem rawSlot_ne_guard (w : Path) (b : RawSweepSlot) (hv : rawSlotValid b)
    (h44 : rawSlotDate b = 44) (g : ℕ) (hg : Donor.guardOffset g) :
    rawSlotSite w b ≠ ((w.site 44).val + g) % 2049 := by
  -- Helper for `markerSite w s i x` with `s + 2 + i = 44`
  have hmark : ∀ s i x : ℕ, s + 2 + i = 44 → i ≤ 7 → x ≤ 2 ^ i →
      (s = 35 → (i, x) ≠ (7, 0) ∧ (i, x) ≠ (7, 128)) →
      Donor.markerSite w s i x ≠ ((w.site 44).val + g) % 2049 := by
    intro s i x hdate hi hx hno35 heq
    have hpow : 2 ^ i ≤ 128 := Nat.pow_le_pow_right (by decide) hi
    have hbw : Donor.bitWord w (s + 1) (i + 1) < 2 ^ (i + 1) := Donor.small _ _
    have hm : Donor.markerSite w s i x ≡
        (w.site s).val * 2 ^ (i + 2) + 1024 + ((if w.dir s = false then 3 else 0) * 2 ^ i + x) [MOD 2049] := by
      have hch : Donor.outerChild w s ≡ 4 * (w.site s).val + (if w.dir s = false then 3 else 0) [MOD 2049] :=
        Nat.mod_mod _ _
      have h1 : Donor.markerSite w s i x ≡ Donor.outerChild w s * 2 ^ i + 1024 + x [MOD 2049] :=
        Nat.mod_mod _ _
      refine h1.trans ((((hch.mul_right (2 ^ i)).add_right 1024).add_right x).trans (Nat.ModEq.of_eq ?_))
      rw [pow_add]; ring
    have h44' : ((w.site 44).val + g) % 2049 ≡
        (w.site s).val * 2 ^ (i + 2) + ((w.dir s).toNat * 2 ^ (i + 1) + Donor.bitWord w (s + 1) (i + 1) + g) [MOD 2049] := by
      have h1 : ((w.site 44).val + g) % 2049 ≡ (w.site 44).val + g [MOD 2049] := Nat.mod_mod _ _
      have hp := path_site_step_decomp w s i
      rw [hdate] at hp
      refine h1.trans ((hp.add_right g).trans (Nat.ModEq.of_eq ?_))
      ring
    have hmod : 1024 + ((if w.dir s = false then 3 else 0) * 2 ^ i + x) ≡
        (w.dir s).toNat * 2 ^ (i + 1) + Donor.bitWord w (s + 1) (i + 1) + g [MOD 2049] :=
      Nat.ModEq.add_left_cancel' ((w.site s).val * 2 ^ (i + 2))
        ((by simpa [add_assoc] using hm).symm.trans ((Nat.ModEq.of_eq heq).trans h44'))
    unfold Nat.ModEq at hmod
    rw [pow_succ] at hbw hmod
    have hne0 : i = 7 → x ≠ 0 := by intro hi7 hx0; subst hi7 hx0; exact (hno35 (by omega)).1 rfl
    have hne128 : i = 7 → x ≠ 128 := by intro hi7 hx128; subst hi7 hx128; exact (hno35 (by omega)).2 rfl
    have hlt128 : i < 7 → 2 ^ i ≤ 64 := fun h => Nat.pow_le_pow_right (by decide) (by omega)
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb : w.dir s <;>
      simp only [hb, Bool.toNat_false, Bool.toNat_true, if_true, Bool.true_eq_false, if_false,
        zero_mul, one_mul, zero_add] at hmod
    all_goals
      (by_cases hi7 : i = 7
       · subst hi7
         have := hne0 rfl; have := hne128 rfl
         omega
       · have := hlt128 (by omega)
         omega)
  rcases b with ⟨t, m⟩ | ⟨s, u⟩
  · cases m with
    | big i =>
      fin_cases i
      · simp [rawSlotDate] at h44; have := t.isLt; omega
      · simp [rawSlotDate] at h44; have := t.isLt; omega
      · simp [rawSlotDate, earlyMarkerCoord] at h44; have := t.isLt; omega
      · simp [rawSlotDate, earlyMarkerCoord] at h44; have := t.isLt; omega
      · simp [rawSlotDate, earlyMarkerCoord] at h44; have := t.isLt; omega
    | small i =>
      have hv' := earlyMarkerCoord_valid (.small i) (by decide) (by decide)
      exact hmark t.val (earlyMarkerCoord (.small i)).1 (earlyMarkerCoord (.small i)).2
        h44 hv'.1 hv'.2.1 (fun ht35 => by
          have := hv ht35
          rcases this with h | h | h
          · exact RootMarker.noConfusion h
          · exact RootMarker.noConfusion h
          · exact h)
  · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩
    · simp [rawSlotDate] at h44; have := s.isLt; omega
    · simp [rawSlotDate] at h44
      have hs43 : 36 + s.val = 43 := by omega
      simp only [rawSlotSite, hs43]
      intro heq
      have hpos : (w.site 44).val = (2 * (w.site 43).val + (w.dir 43).toNat) % 2049 := by
        rw [w.follows]; rfl
      have h1 : Donor.siteO w 43 ≡ 2 * (w.site 43).val + (1024 + 2 * (!(w.dir 43)).toNat) [MOD 2049] := by
        unfold Donor.siteO; exact Nat.ModEq.of_eq (by ring) |> (Nat.mod_mod _ _).trans
      have h2 : ((w.site 44).val + g) % 2049 ≡ 2 * (w.site 43).val + ((w.dir 43).toNat + g) [MOD 2049] := by
        rw [hpos, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact (Nat.mod_mod _ _).trans (Nat.ModEq.of_eq (by ring))
      have hmod : 1024 + 2 * (!(w.dir 43)).toNat ≡ (w.dir 43).toNat + g [MOD 2049] :=
        Nat.ModEq.add_left_cancel' (2 * (w.site 43).val) (h1.symm.trans ((Nat.ModEq.of_eq heq).trans h2))
      unfold Nat.ModEq at hmod
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb : w.dir 43 <;>
        simp [hb] at hmod
    · exact hmark (36 + s.val) i.val x.val h44 (by omega) hv.2 (fun h => by omega)

theorem rawSlot_pair_inj (w : Path) {b1 b2 : RawSweepSlot}
    (hv1 : rawSlotValid b1) (hv2 : rawSlotValid b2)
    (hdate : rawSlotDate b1 = rawSlotDate b2) (hsite : rawSlotSite w b1 = rawSlotSite w b2) :
    b1 = b2 := by
  -- Helper: two slots with `rawSlotRoot b1 < rawSlotRoot b2` cannot share `(date, site)`
  have hlt_imp : ∀ {x1 x2 : RawSweepSlot}, rawSlotValid x1 → rawSlotValid x2 →
      rawSlotRoot x1 < rawSlotRoot x2 → rawSlotDate x1 = rawSlotDate x2 →
      rawSlotSite w x1 ≠ rawSlotSite w x2 := by
    intro x1 x2 hx1 hx2 hlt hd heq
    have hp1 := rawSlot_placed w x1 hx1
    have hp2 := rawSlot_placed w x2 hx2
    -- Subcase A: `rawSlotDate x1 = rawSlotRoot x1 + 1` (so `x1` is `O(s1)`, `x2` is `D(s1+1)`)
    by_cases h1 : rawSlotDate x1 = rawSlotRoot x1 + 1
    · have hs2 : rawSlotRoot x2 = rawSlotRoot x1 + 1 := by omega
      have hd2 : rawSlotDate x2 = rawSlotRoot x2 := by omega
      -- `x1` must be `O`, `x2` must be `D`
      have hO : rawSlotSite w x1 = Donor.siteO w (rawSlotRoot x1) := by
        rcases x1 with ⟨t, m⟩ | ⟨s, u⟩
        · cases m with
          | big i => fin_cases i <;> simp [rawSlotDate, rawSlotRoot, rawSlotSite, earlyMarkerCoord] at h1 ⊢
          | small i => simp [rawSlotDate, rawSlotRoot] at h1
        · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩ <;> simp [rawSlotDate, rawSlotRoot, rawSlotSite] at h1 ⊢
      have hD : rawSlotSite w x2 = Donor.siteD w (rawSlotRoot x1 + 1) := by
        rw [← hs2]
        rcases x2 with ⟨t, m⟩ | ⟨s, u⟩
        · cases m with
          | big i => fin_cases i <;> simp [rawSlotDate, rawSlotRoot, rawSlotSite, earlyMarkerCoord] at hd2 ⊢
          | small i => simp [rawSlotDate, rawSlotRoot] at hd2
        · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩ <;> simp [rawSlotDate, rawSlotRoot, rawSlotSite] at hd2 ⊢
      rw [hO, hD] at heq
      unfold Donor.siteO Donor.siteD at heq
      have hpos : (w.site (rawSlotRoot x1 + 1)).val =
          (2 * (w.site (rawSlotRoot x1)).val + (w.dir (rawSlotRoot x1)).toNat) % 2049 := by
        rw [w.follows]; rfl
      rw [hpos, Nat.add_mod ((2 * (w.site (rawSlotRoot x1)).val + (w.dir (rawSlotRoot x1)).toNat) % 2049 + 1024),
        Nat.add_mod ((2 * (w.site (rawSlotRoot x1)).val + (w.dir (rawSlotRoot x1)).toNat) % 2049),
        Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mod] at heq
      have hmod : 2 * (!(w.dir (rawSlotRoot x1))).toNat ≡
          (w.dir (rawSlotRoot x1)).toNat + (!(w.dir (rawSlotRoot x1 + 1))).toNat [MOD 2049] :=
        Nat.ModEq.add_left_cancel' (2 * (w.site (rawSlotRoot x1)).val + 1024)
          (by simpa [add_assoc, add_comm, add_left_comm] using heq)
      unfold Nat.ModEq at hmod
      cases w.dir (rawSlotRoot x1) <;> cases w.dir (rawSlotRoot x1 + 1) <;> simp at hmod
    · -- Subcase B: `x1` is `markerSite (s1, i1, y1)` (`rawSlotDate x1 = s1 + 2 + i1`, `i1 ≤ 7`)
      have hge2 : rawSlotRoot x1 + 2 ≤ rawSlotDate x1 := by omega
      set s1 := rawSlotRoot x1
      set i1 := rawSlotDate x1 - s1 - 2
      have hi1 : i1 ≤ 7 := by omega
      have hmark1 : ∃ y1 ≤ 2 ^ i1, rawSlotSite w x1 = Donor.markerSite w s1 i1 y1 := by
        rcases x1 with ⟨t, m⟩ | ⟨s, u⟩
        · cases m with
          | big i =>
            fin_cases i
            · simp [s1, rawSlotDate, rawSlotRoot] at hge2
            · simp [s1, rawSlotDate, rawSlotRoot] at hge2
            · have hv := earlyMarkerCoord_valid (.big 2) (by decide) (by decide)
              exact ⟨(earlyMarkerCoord (.big 2)).2, by simpa [i1, s1, rawSlotDate, rawSlotRoot] using hv.2.1, rfl⟩
            · have hv := earlyMarkerCoord_valid (.big 3) (by decide) (by decide)
              exact ⟨(earlyMarkerCoord (.big 3)).2, by simpa [i1, s1, rawSlotDate, rawSlotRoot] using hv.2.1, rfl⟩
            · have hv := earlyMarkerCoord_valid (.big 4) (by decide) (by decide)
              exact ⟨(earlyMarkerCoord (.big 4)).2, by simpa [i1, s1, rawSlotDate, rawSlotRoot] using hv.2.1, rfl⟩
          | small i =>
            have hv := earlyMarkerCoord_valid (.small i) (by decide) (by decide)
            exact ⟨(earlyMarkerCoord (.small i)).2, by simpa [i1, s1, rawSlotDate, rawSlotRoot] using hv.2.1, rfl⟩
        · rcases u with ⟨⟩ | ⟨⟩ | ⟨i, x⟩
          · simp [s1, rawSlotDate, rawSlotRoot] at hge2
          · simp [s1, rawSlotDate, rawSlotRoot] at hge2
          · exact ⟨x.val, by simpa [i1, s1, rawSlotDate, rawSlotRoot] using hx1.2, by
              simp [rawSlotSite, s1, i1, rawSlotDate, rawSlotRoot]⟩
      obtain ⟨y1, hy1, hsite1⟩ := hmark1
      have hsh2 := Donor.placed_shift w (rawSlotRoot x2) (rawSlotDate x2 - rawSlotRoot x2)
        (rawSlotSite w x2) hp2.1 (s1 + 1) (by omega)
      rw [show rawSlotRoot x2 - (s1 + 1) + (rawSlotDate x2 - rawSlotRoot x2) = i1 + 1 by omega] at hsh2
      obtain ⟨y2, hy2, hsite2⟩ := hsh2
      have hm1 : rawSlotSite w x1 ≡
          (w.site s1).val * 2 ^ (i1 + 2) + 1024 + ((if w.dir s1 = false then 3 else 0) * 2 ^ i1 + y1) [MOD 2049] := by
        rw [hsite1]
        have hch : Donor.outerChild w s1 ≡ 4 * (w.site s1).val + (if w.dir s1 = false then 3 else 0) [MOD 2049] :=
          Nat.mod_mod _ _
        have h1' : Donor.markerSite w s1 i1 y1 ≡ Donor.outerChild w s1 * 2 ^ i1 + 1024 + y1 [MOD 2049] :=
          Nat.mod_mod _ _
        refine h1'.trans ((((hch.mul_right (2 ^ i1)).add_right 1024).add_right y1).trans (Nat.ModEq.of_eq ?_))
        rw [pow_add]; ring
      have hm2 : rawSlotSite w x2 ≡
          (w.site s1).val * 2 ^ (i1 + 2) + 1024 + ((w.dir s1).toNat * 2 ^ (i1 + 1) + y2) [MOD 2049] := by
        have hstep : (w.site (s1 + 1)).val ≡ 2 * (w.site s1).val + (w.dir s1).toNat [MOD 2049] := by
          rw [w.follows]; exact Nat.mod_mod _ _
        have h1' : rawSlotSite w x2 ≡ (w.site (s1 + 1)).val * 2 ^ (i1 + 1) + 1024 + y2 [MOD 2049] := hsite2
        refine h1'.trans ((((hstep.mul_right (2 ^ (i1 + 1))).add_right 1024).add_right y2).trans (Nat.ModEq.of_eq ?_))
        rw [show i1 + 2 = (i1 + 1) + 1 by omega, pow_succ]; ring
      have hmod : (if w.dir s1 = false then 3 else 0) * 2 ^ i1 + y1 ≡
          (w.dir s1).toNat * 2 ^ (i1 + 1) + y2 [MOD 2049] :=
        Nat.ModEq.add_left_cancel' ((w.site s1).val * 2 ^ (i1 + 2) + 1024)
          (hm1.symm.trans ((Nat.ModEq.of_eq heq).trans hm2))
      unfold Nat.ModEq at hmod
      have hpow : 2 ^ i1 ≤ 128 := Nat.pow_le_pow_right (by decide) hi1
      rw [pow_succ] at hy2 hmod
      cases hb : w.dir s1 <;>
        simp only [hb, Bool.toNat_false, Bool.toNat_true, if_true, Bool.true_eq_false, if_false,
          zero_mul, one_mul, zero_add] at hmod <;>
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod <;> omega
  -- Now compare `rawSlotRoot b1` vs `rawSlotRoot b2`
  rcases lt_trichotomy (rawSlotRoot b1) (rawSlotRoot b2) with hlt | hroot | hgt
  · exact (hlt_imp hv1 hv2 hlt hdate hsite).elim
  · -- Same root `rawSlotRoot b1 = rawSlotRoot b2`!
    rcases b1 with ⟨t1, m1⟩ | ⟨s1, u1⟩ <;> rcases b2 with ⟨t2, m2⟩ | ⟨s2, u2⟩
    · have ht : t1 = t2 := Fin.ext hroot; subst ht
      congr 1; congr 1
      by_cases hm1 : m1 = .big 0 ∨ m1 = .big 1 <;> by_cases hm2 : m2 = .big 0 ∨ m2 = .big 1
      · rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp [rawSlotDate] at hdate ⊢
      · rcases hm1 with rfl | rfl <;> (cases m2 with
          | big i => fin_cases i <;> simp_all [rawSlotDate, earlyMarkerCoord]
          | small i => simp [rawSlotDate] at hdate; omega)
      · rcases hm2 with rfl | rfl <;> (cases m1 with
          | big i => fin_cases i <;> simp_all [rawSlotDate, earlyMarkerCoord]
          | small i => simp [rawSlotDate] at hdate; omega)
      · push_neg at hm1 hm2
        have hv1' := earlyMarkerCoord_valid m1 hm1.1 hm1.2
        have hv2' := earlyMarkerCoord_valid m2 hm2.1 hm2.2
        have hi_eq : (earlyMarkerCoord m1).1 = (earlyMarkerCoord m2).1 := by
          have hd1 : rawSlotDate (.inl (t1, m1)) = t1.val + 2 + (earlyMarkerCoord m1).1 := by
            cases m1 with | big i => fin_cases i <;> simp_all [rawSlotDate] | small _ => rfl
          have hd2 : rawSlotDate (.inl (t1, m2)) = t1.val + 2 + (earlyMarkerCoord m2).1 := by
            cases m2 with | big i => fin_cases i <;> simp_all [rawSlotDate] | small _ => rfl
          omega
        have hs1 : rawSlotSite w (.inl (t1, m1)) = Donor.markerSite w t1.val (earlyMarkerCoord m1).1 (earlyMarkerCoord m1).2 := by
          cases m1 with | big i => fin_cases i <;> simp_all [rawSlotSite] | small _ => rfl
        have hs2 : rawSlotSite w (.inl (t1, m2)) = Donor.markerSite w t1.val (earlyMarkerCoord m2).1 (earlyMarkerCoord m2).2 := by
          cases m2 with | big i => fin_cases i <;> simp_all [rawSlotSite] | small _ => rfl
        rw [hs1, hs2, hi_eq] at hsite
        have hmod : (earlyMarkerCoord m1).2 ≡ (earlyMarkerCoord m2).2 [MOD 2049] :=
          Nat.ModEq.add_left_cancel' (Donor.outerChild w t1.val * 2 ^ (earlyMarkerCoord m2).1 + 1024) hsite
        have hpow1 : 2 ^ (earlyMarkerCoord m1).1 ≤ 128 := Nat.pow_le_pow_right (by decide) hv1'.1
        have hpow2 : 2 ^ (earlyMarkerCoord m2).1 ≤ 128 := Nat.pow_le_pow_right (by decide) hv2'.1
        have hx_eq : (earlyMarkerCoord m1).2 = (earlyMarkerCoord m2).2 := by
          unfold Nat.ModEq at hmod
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        exact earlyMarkerCoord_inj m1 m2 hm1.1 hm1.2 hm2.1 hm2.2 (Prod.ext hi_eq hx_eq)
    · simp [rawSlotRoot] at hroot; have := t1.isLt; omega
    · simp [rawSlotRoot] at hroot; have := t2.isLt; omega
    · have hs : s1 = s2 := Fin.ext (by simp [rawSlotRoot] at hroot; omega); subst hs
      congr 1; congr 1
      rcases u1 with ⟨⟩ | ⟨⟩ | ⟨i1, x1⟩ <;> rcases u2 with ⟨⟩ | ⟨⟩ | ⟨i2, x2⟩
      · rfl
      · simp [rawSlotDate] at hdate
      · simp [rawSlotDate] at hdate
      · simp [rawSlotDate] at hdate
      · rfl
      · simp [rawSlotDate] at hdate
      · simp [rawSlotDate] at hdate
      · simp [rawSlotDate] at hdate
      · simp only [rawSlotDate] at hdate
        have hi : i1 = i2 := Fin.ext (by omega); subst hi
        simp only [rawSlotSite] at hsite
        have hmod : x1.val ≡ x2.val [MOD 2049] :=
          Nat.ModEq.add_left_cancel' (Donor.outerChild w (36 + s1.val) * 2 ^ i1.val + 1024) hsite
        have hpow : 2 ^ i1.val ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
        have hx : x1 = x2 := Fin.ext (by
          unfold Nat.ModEq at hmod
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod)
        rw [hx]
  · exact (hlt_imp hv2 hv1 hgt hdate.symm hsite.symm).elim

theorem guardSource_distant {h : ℕ} (w : Path) (δ : Fin h → UnionLaw.Shift) (i : Fin h) :
    Donor.distant w 44 (Tariff.guardSource w δ i) := by
  have hmem : (δ i).val ∈ Witness.offsets := (δ i).property
  simp only [Witness.offsets, mem_insert, mem_singleton] at hmem
  have hval : ∀ z : ℤ, z ∈ ({512, 513, 1024, 1025, 1536, 1537} : Finset ℤ) →
      512 ≤ (Contacts.siteOf ⟨z, by simpa [Witness.offsets] using ‹_›⟩).val ∧
      (Contacts.siteOf ⟨z, by simpa [Witness.offsets] using ‹_›⟩).val ≤ 1537 := by
    intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlo : 512 ≤ (Contacts.siteOf (δ i)).val ∧ (Contacts.siteOf (δ i)).val ≤ 1537 := by
    rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
    all_goals
      have heq : δ i = ⟨_, by simp [Witness.offsets]⟩ := Subtype.ext h1
      rw [heq]; decide
  refine ⟨(Contacts.siteOf (δ i)).val, hlo.1, hlo.2, ?_⟩
  unfold Tariff.guardSource
  rw [Fin.val_add, add_comm, Nat.mod_mod]

theorem guardSource_offset {h : ℕ} (w : Path) (δ : Fin h → UnionLaw.Shift) (i : Fin h) :
    ∃ g, Donor.guardOffset g ∧ Tariff.guardSource w δ i = ((w.site 44).val + g) % 2049 := by
  have hmem : (δ i).val ∈ Witness.offsets := (δ i).property
  simp only [Witness.offsets, mem_insert, mem_singleton] at hmem
  refine ⟨(Contacts.siteOf (δ i)).val, ?_, ?_⟩
  · rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
    all_goals
      have heq : δ i = ⟨_, by simp [Witness.offsets]⟩ := Subtype.ext h1
      rw [heq]; unfold Donor.guardOffset; decide
  · unfold Tariff.guardSource; rw [Fin.val_add, add_comm]

/-! ## 3. Peak-only `sweep_row_count` (replacing `FirstCover.admissible` with `∀ b, t.adjust k b ≤ m`) -/

private theorem sweep_out_limit {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3}
    {t : Timeline} {r : Ticket} {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
    (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
    (i : I) (hi : i ∈ D) (m : ℕ) (hpeak : ∀ z : Fin 9, t.adjust k z ≤ m)
    (s : ℕ) (hs : s ≤ 8) :
    (univ.filter fun a => b.out a ∧ ((b.loc a).finish - 1) / 4 = s).card ≤
      m + if Event.width k = 16 ∧ s = 0 then 2 else 0 := by
  let z : Fin 11 := ⟨s, by omega⟩
  let W := univ.filter fun a : Runs t c => runBlock t c a = z ∧ p.departs k t r c x a
  let f := fun a : Runs t c => (Sum.inr (.inl a) : Visits t c P N)
  have sub : (univ.filter fun a => b.out a ∧ ((b.loc a).finish - 1) / 4 = s) ⊆ W.image f := by
    intro a ha
    obtain ⟨out, eq⟩ := (mem_filter.mp ha).2
    rcases a with u | a | n
    · exact False.elim out
    · refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ?_, out⟩, rfl⟩
      change ((p.runPoint k t r c x a).finish - 1) / 4 = s at eq
      obtain ⟨lo, dur, up⟩ := p.run_times k t r c x a
      exact Fin.ext (show (runBlock t c a).val = s by omega)
    · exact False.elim out
  have limit : t.exits z - (if k.val = 0 ∧ s = 0 then 2 else 0) ≤ m := hpeak ⟨s, by omega⟩
  have bound : W.card ≤ t.exits z := p.departure_count k t r S c
    (b.labels i) x (b.naming i) b.fallback (b.tape i) (h.active i hi) z
  have width : k.val = 0 → Event.width k = 16 := fun eq => by simp [Event.width, eq]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  split_ifs at * <;> omega

private theorem sweep_reads_count {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3}
    {t : Timeline} {r : Ticket} {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
    [Fintype I] [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    (b : p.Reads k t r S c x I P N) (D : Finset I) {n : ℕ}
    (e : Fin n ≃ Visits t c P N) (m : ℕ) (M A : Finset P) (guard : P → Bool)
    (hq : 0 < q) (hpeak : ∀ z : Fin 9, t.adjust k z ≤ m)
    (sorted : Monotone (fun z => Reads.priority (b.loc (e z))))
    (properties : D.Nonempty → b.Valid D ∧ b.Layout D M A guard)
    (same : ∀ i ∈ D, ∀ z, (b.tape i z).1 = Event.owner k r ↔ z ∈ S)
    (recover : ∀ i ∈ D, ∀ j ∈ D, b.tape i = b.tape j →
      (∀ a, b.pick a i = b.pick a j) → i = j) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card * b.bill e m M A guard := by
  rcases D.eq_empty_or_nonempty with zero | live
  · rw [zero, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (by unfold Retained.Prefix.share; positivity) (b.bill_nn _ _ _ _ _)
  obtain ⟨valid, layout⟩ := properties live
  have hw : Event.width k ≤ 2049 := (Event.limits k).2.trans (by decide)
  have width : 2 ≤ Event.width k := by fin_cases k <;> decide
  have paid := b.paid D valid e m M A guard layout sorted
  refine b.direct_count D valid (Event.owner k r) (b.rateAt e m M guard) (b.donor A)
    (b.rate_nn e m M guard) (b.donor_nn A) hw width hq rfl same recover
    (A.image Sum.inl) b.allowed (b.allowed_of_ne A) e sorted ?_
  apply Reads.rates_of_deductions b.loc b.pick (b.rateAt e m M guard) (b.donor A) e D _ paid.forced
  intro a fresh
  obtain ⟨i, hi⟩ := live
  obtain ⟨stop, g, hg, dest, R, ded, bound⟩ := paid.point a fresh
  have small : (b.loc a).src < 2049 := by
    rw [← (b.witness D valid i hi a).1]; exact Fin.isLt _
  refine ⟨small, R, b.credit a g, ded, b.credit_nn _ _, ?_, ?_⟩
  · exact b.cover_pair D valid a g e sorted (b.donor A) (fun y => b.donor_nn A y a) stop fresh dest (paid.donor a fresh)
  · have hcredit : ∑ y, b.credit a g y ≤ b.surcharge a g m := by
      unfold Reads.credit Reads.surcharge
      rw [sum_add_distrib, b.declineCost_sum]
      refine add_le_add ?_ le_rfl
      exact Reads.exitCost_le b.loc b.out a g _ _ ((b.span D valid a).1.trans (b.span D valid a).2)
        hg b.out_pos (sweep_out_limit b D valid i hi m hpeak)
    exact le_trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl hcredit) (Retained.Prefix.scale_pos _).le) bound

theorem sweep_row_count {G N L : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
    {A : Finset (ℕ × ℕ)} (age src : G → ℕ) (endSite : Fin h → ℕ)
    (fallback : Fin q) (labels : L → Fin 11 → Option (Fin q))
    (date : N → ℕ) (near : L → N → Fin q)
    (D : Finset (RowData k q h t c L (↥A) G))
    [Fintype G] [DecidableEq G] [DecidableEq N] [Fintype N] [Subsingleton N] [Fintype L]
    (hide : G → Prop) (m : ℕ)
    (hq : 0 < q) (hpeak : ∀ z : Fin 9, t.adjust k z ≤ m)
    (tests : D.Nonempty → (p.readRows k t r S c x fallback labels
        (observationPoint A age src endSite) date near).Valid D ∧
      (p.readRows k t r S c x fallback labels
        (observationPoint A age src endSite) date near).Layout D
        (firstGroup G (↥A) h) (usable G (↥A) h hide) isGuard)
    (same : ∀ i ∈ D, ∀ z, (i.1.1 z).1 = Event.owner k r ↔ z ∈ S)
    (unique : ∀ i ∈ D, ∀ j ∈ D, i.2.2 = j.2.2 → i.1.2.1 = j.1.2.1) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card *
        rowCost (p := p) (x := x) (S := S) (r := r) (A := A)
          age src endSite fallback labels date near hide m := by
  unfold rowCost
  split_ifs with hontime
  · exact sweep_reads_count _ D _ m _ _ _ hq hpeak
      (Reads.stable_sorted (fun v => Reads.priority ((p.readRows k t r S c x fallback labels
        (observationPoint A age src endSite) date near).loc v)) Reads.rowTie)
      tests same (recover_rows p k t r S c x fallback labels _ date near D unique)
  · by_cases ne : D.Nonempty
    · obtain ⟨i, hi⟩ := ne
      obtain ⟨valid, layout⟩ := tests ⟨i, hi⟩
      have size := Fintype.card_le_of_injective i.2.2 i.2.2.injective
      rw [Fintype.card_fin] at size
      exact (hontime ⟨(p.readRows k t r S c x fallback labels
        (observationPoint A age src endSite) date near).on_time D valid isGuard i hi layout.frame layout.endAt, size⟩).elim
    · simp [not_nonempty_iff_eq_empty.mp ne]

/-! ## 4. Sweep weights, `occupiedBoard`, and `Donor.covered` bridge -/

/-- Sweep `Tariff.Weights` for fixed `(k, q, t, S, δ, r)` with `L = Unit`. -/
def sweepWeights {q h : ℕ} (k : Fin 3) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → UnionLaw.Shift) (r : Ticket) : Tariff.Weights k q Unit :=
  fun v M _ =>
    if InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
        Refresh.tapeCounts (bundle45 k v) (Event.path k r) t ∧
        sweepCovered45 (bundle45 k v) (Event.path k r) M then
      ((univ.filter fun g : Fin h → Fin q =>
        UnionLaw.positioned (Refresh.relSites k (r, v)) 0 g δ).card : ℚ) /
        (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ)
    else 0

theorem sweepWeights_nonneg {q h : ℕ} (k : Fin 3) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → UnionLaw.Shift) (r : Ticket) (v : Fin q → Donor.Tape45 (Event.width k))
    (M : Fin 11 → FirstCover.Miss) (l : Unit) :
    0 ≤ sweepWeights k t S δ r v M l := by
  unfold sweepWeights; split_ifs <;> positivity

/-- Set of occupied `Board.paid b` slots on `SweepBoard` for tape bundle `v`. -/
def occupiedBoard {q h : ℕ} (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Donor.Tape45 (Event.width k)) : Finset (SweepBoard k t h) :=
  univ.filter fun x =>
    match x with
    | .inl (.inr (.inl b)) =>
      Refresh.occupied (bundle45 k v) (rawSlotDate b.1) (rawSlotSite (Event.path k r) b.1)
    | _ => False

/-- Paid roots sublist of `sweepAllRoots` corresponding to `paidDates 44 M .normal`. -/
def paidSweepRoots {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) (M : Fin 11 → FirstCover.Miss) : List (Donor.Root (SweepBoard k tl h)) :=
  ((List.range 44).filter fun s => decide (s ∈ paidDates 44 M .normal)).map (sweepRootAt w loc tr)

theorem paidSweepRoots_sublist {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) (M : Fin 11 → FirstCover.Miss) :
    (paidSweepRoots w loc tr M).Sublist (sweepAllRoots w loc tr) :=
  (List.filter_sublist).map _

theorem paidSweepRoots_prod_le {k : Fin 3} {tl : Timeline} {h : ℕ}
    (w : Path) (loc : SweepBoard k tl h → Retained.Prefix.Interval)
    (tr : TripleCertData) (sp : SweepParams) (M : Fin 11 → FirstCover.Miss)
    (hdag : checkTripleTransferDAG tr sp = true) :
    ((paidSweepRoots w loc tr M).map Donor.Root.H).prod ≤
      ∏ s : ↥(paidDates 44 M .normal), ((sweepTariff sp).rates k).price s.val := by
  unfold checkTripleTransferDAG at hdag
  simp only [Bool.and_eq_true] at hdag
  have hokRho := hdag.1.2
  have hH_le : ∀ s < 44, (sweepRootAt w loc tr s).H ≤ ((sweepTariff sp).rates k).price s := by
    intro s hs44
    have hrho := of_decide_eq_true (List.all_eq_true.mp hokRho s (List.mem_range.mpr hs44))
    have hH_eq : (sweepRootAt w loc tr s).H = (tr.rho88.getD s 0 : ℚ) / 2^88 := by
      unfold sweepRootAt; split_ifs <;> rfl
    have hrate_eq : ((sweepTariff sp).rates k).price s = (sp.rho.getD s 0 : ℚ) / 2^88 := by
      simp [Tariff.rates, sweepTariff, show s ≠ 44 by omega]
    rw [hH_eq, hrate_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hrho) (by positivity)
  have hsub44 : ∀ s ∈ paidDates 44 M .normal, s < 44 := by
    intro s hs
    simp only [paidDates, mem_filter, mem_range] at hs
    exact hs.1
  let L := (List.range 44).filter fun s => decide (s ∈ paidDates 44 M .normal)
  have hnodup : L.Nodup := (List.nodup_range).filter _
  have htoFinset : L.toFinset = paidDates 44 M .normal := by
    ext s; simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub44 s h, h⟩⟩
  unfold paidSweepRoots
  rw [List.map_map, ← List.prod_toFinset _ hnodup, htoFinset]
  rw [← Finset.prod_coe_sort (paidDates 44 M .normal)]
  refine Finset.prod_le_prod (fun s _ => (sweepRootAt w loc tr s.val).hh) (fun s _ => hH_le s.val (hsub44 s.val s.property))

/-- Slot root-turn index on `SweepBoard` for `Donor.covered_of_order`. -/
def boardSlotRoot {k : Fin 3} {tl : Timeline} {h : ℕ} : SweepBoard k tl h → ℕ
  | .inl (.inr (.inl b)) => rawSlotRoot b.1
  | _ => 44

theorem sweep_covered_of_45 {q h : ℕ} (k : Fin 3) (t : Timeline) (r : Ticket)
    (loc : SweepBoard k t h → Retained.Prefix.Interval)
    (hloc_paid : ∀ b : SweepSlot k, loc (Board.paid b) = sweepOrdinary k (Event.path k r) b)
    (tr : TripleCertData) (hq : tr.q = q)
    (M : Fin 11 → FirstCover.Miss) (v : Fin q → Donor.Tape45 (Event.width k))
    (hcov : sweepCovered45 (bundle45 k v) (Event.path k r) M) :
    Donor.covered (Board.eligible loc) (occupiedBoard k t r v)
      (paidSweepRoots (Event.path k r) loc tr M).reverse := by
  let w := Event.path k r
  let L := ((List.range 44).filter fun s => decide (s ∈ paidDates 44 M .normal)).reverse
  have hrev : (paidSweepRoots w loc tr M).reverse = L.map (sweepRootAt w loc tr) := by
    unfold paidSweepRoots; rw [List.map_reverse]
  rw [hrev]
  -- Assign index `s` to each root in `L.map (sweepRootAt w loc tr)` via `List.Pairwise`
  -- Wait: `covered_of_order` takes `idx : Root X → ℕ`! If two const roots have equal `H`, they could be equal!
  -- Even simpler: prove `covered` directly by induction on `L` using `L.Pairwise (· > ·)`!
  have hsorted : L.Pairwise (fun a b => b < a) := by
    unfold L
    rw [List.pairwise_reverse]
    exact (List.pairwise_lt_range).filter _
  have hmem_paid : ∀ s ∈ L, s ∈ paidDates 44 M .normal ∧ s < 44 := by
    intro s hs
    simp only [L, List.mem_reverse, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
    exact ⟨hs.2, hs.1⟩
  have howner : ∀ s < 44, ∀ x, Donor.owns (sweepRootAt w loc tr s) x → boardSlotRoot x = s := by
    intro s hs44 x ⟨U, hU, hxU⟩
    unfold sweepRootAt at hU
    split_ifs at hU with hs36 hact
    · unfold boardActiveRoot at hU
      split_ifs at hU with hall
      · obtain ⟨m, hmx⟩ := hall x hxU
        unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
        rw [← Option.some.inj hmx]; rfl
      · exact (hU rfl).elim
    · unfold constRoot at hU
      split_ifs at hU with hUe
      · subst hUe; exact (Finset.notMem_empty _ hxU).elim
      · exact (hU rfl).elim
    · unfold boardLateRoot lateRoot lateCoeff at hU
      by_cases h1 : U = {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inl ()), trivial, _⟩}
      · rw [h1, mem_singleton] at hxU; rw [hxU]; simp [boardSlotRoot, rawSlotRoot]; omega
      by_cases h2 : U = {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
      · rw [h2, mem_singleton] at hxU; rw [hxU]; simp [boardSlotRoot, rawSlotRoot]; omega
      have h3 : U ∈ (Refresh.complete w (36 + (s - 36))).image (fun A => A.image (lateTipSite k t h ⟨s - 36, by omega⟩)) := by
        by_contra hn; simp [h1, h2, hn] at hU
      obtain ⟨A, _, rfl⟩ := mem_image.mp h3
      obtain ⟨u, _, rfl⟩ := mem_image.mp hxU
      unfold lateTipSite; split_ifs <;> (simp [boardSlotRoot, rawSlotRoot]; omega)
  have hdir : ∀ x y : SweepBoard k t h, Board.eligible loc x y →
      (∃ b : SweepSlot k, x = Board.paid b) → (∃ b : SweepSlot k, y = Board.paid b) →
      boardSlotRoot x < boardSlotRoot y := by
    intro x y helig ⟨bx, rfl⟩ ⟨by_, rfl⟩
    have hne := helig.2
    rw [hloc_paid bx, hloc_paid by_] at hne
    have hpx := rawSlot_placed w bx.1 bx.2.1
    have hpy := rawSlot_placed w by_.1 by_.2.1
    exact (Donor.earlier_of_placed w (rawSlotRoot bx.1) (rawSlotDate bx.1 - rawSlotRoot bx.1)
      (rawSlotRoot by_.1) (rawSlotDate by_.1 - rawSlotRoot by_.1) _
      hpx.1 hpy.1 (by simp [Retained.Prefix.leg, sweepOrdinary, Retained.Prefix.atPoint]; omega)
      (by simp [Retained.Prefix.leg, sweepOrdinary, Retained.Prefix.atPoint]; omega)
      hpy.2.2.1 hne).1
  have hown_paid : ∀ s < 44, ∀ x, Donor.owns (sweepRootAt w loc tr s) x → ∃ b : SweepSlot k, x = Board.paid b := by
    intro s hs44 x ⟨U, hU, hxU⟩
    unfold sweepRootAt at hU
    split_ifs at hU with hs36 hact
    · unfold boardActiveRoot at hU
      split_ifs at hU with hall
      · obtain ⟨m, hmx⟩ := hall x hxU
        unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
        exact ⟨_, (Option.some.inj hmx).symm⟩
      · exact (hU rfl).elim
    · unfold constRoot at hU; split_ifs at hU with hUe
      · subst hUe; exact (Finset.notMem_empty _ hxU).elim
      · exact (hU rfl).elim
    · unfold boardLateRoot lateRoot lateCoeff at hU
      by_cases h1 : U = {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inl ()), trivial, _⟩}
      · rw [h1, mem_singleton] at hxU; exact ⟨_, hxU⟩
      by_cases h2 : U = {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
      · rw [h2, mem_singleton] at hxU; exact ⟨_, hxU⟩
      have h3 : U ∈ (Refresh.complete w (36 + (s - 36))).image (fun A => A.image (lateTipSite k t h ⟨s - 36, by omega⟩)) := by
        by_contra hn; simp [h1, h2, hn] at hU
      obtain ⟨A, _, rfl⟩ := mem_image.mp h3
      obtain ⟨u, _, rfl⟩ := mem_image.mp hxU
      unfold lateTipSite; split_ifs <;> exact ⟨_, rfl⟩
  have hhit : ∀ s ∈ L, 1 ≤ ∑ U ∈ (occupiedBoard k t r v).powerset, (sweepRootAt w loc tr s).coeff U := by
    intro s hs
    obtain ⟨hspaid, hs44⟩ := hmem_paid s hs
    have hmem_M : (⟨s % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ∈ M ⟨s / 4, by omega⟩ := by
      simp only [paidDates, mem_filter, mem_range] at hspaid
      obtain ⟨_, h2⟩ := hspaid
      simpa [FirstCover.Tariff.missed, Front.slot] using h2
    have hcov_s := hcov ⟨s / 4, by omega⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩ hmem_M
    simp only [show 4 * (s / 4) + s % 4 = s by omega] at hcov_s
    have hocc_reach : ∀ b : RawSweepSlot, rawSlotValid b →
        Refresh.occupied (bundle45 k v) (rawSlotDate b) (rawSlotSite w b) →
        1024 < Event.width k * 2 ^ rawSlotDate b := by
      intro b hv ⟨l, hl⟩
      by_contra hle
      push_neg at hle
      have hpl := rawSlot_placed w b hv
      have hw0 : (w.site 0).val < Event.width k := (Event.owner k r).isLt
      have hv0 : ((paths45 k v l).site 0).val < Event.width k := (v l).1.isLt
      have hsite_lt : rawSlotSite w b < 2049 := by
        rcases b with ⟨t0, m⟩ | ⟨s0, u0⟩
        · cases m with
          | big i => fin_cases i <;> exact Nat.mod_lt _ (by decide)
          | small i => exact Nat.mod_lt _ (by decide)
        · rcases u0 with ⟨⟩ | ⟨⟩ | ⟨i, x⟩ <;> exact Nat.mod_lt _ (by decide)
      have hun := placed_unreachable w (paths45 k v l) hw0 hv0 (rawSlotRoot b) (rawSlotDate b - rawSlotRoot b)
        (rawSlotSite w b) hpl.1 (by rwa [Nat.add_sub_of_le hpl.2.1])
      rw [Nat.add_sub_of_le hpl.2.1, Nat.mod_eq_of_lt hsite_lt] at hun
      exact hun hl
    unfold sweepRootAt
    split_ifs with hs36 hact
    · -- Active early root `s < 36`
      let t0 : Fin 36 := ⟨s, hs36⟩
      let S_occ := pullEarly k t h t0 (occupiedBoard k t r v)
      have hpow_eq : ∑ U ∈ (occupiedBoard k t r v).powerset,
          (boardActiveRoot loc t0 _ _ _ _).coeff U =
          ∑ S ∈ S_occ.powerset, sweepMarkers.coeff _ _ S := by
        let G := (occupiedBoard k t r v).powerset.filter fun U =>
          ∀ x ∈ U, ∃ m : RootMarker, earlyBoardOpt k t h t0 m = some x
        rw [← sum_filter_of_ne (p := fun U => ∀ x ∈ U, ∃ m, earlyBoardOpt k t h t0 m = some x)
          (fun U _ hne => by unfold boardActiveRoot at hne; split_ifs at hne with h; exact h; exact (hne rfl).elim)]
        refine Finset.sum_bij (fun U _ => pullEarly k t h t0 U) ?_ ?_ ?_ ?_
        · intro U hU
          rw [mem_powerset]
          intro m hm
          obtain ⟨x, hxU, hmx⟩ := (mem_filter.mp hm).2
          exact mem_filter.mpr ⟨mem_univ _, x, (mem_powerset.mp (mem_filter.mp hU).1) hxU, hmx⟩
        · intro U1 hU1 U2 hU2 heq
          have h1 := (mem_filter.mp hU1).2
          have h2 := (mem_filter.mp hU2).2
          ext x; constructor
          · intro hx1; obtain ⟨m, hmx⟩ := h1 x hx1
            have hm1 : m ∈ pullEarly k t h t0 U1 := mem_filter.mpr ⟨mem_univ _, x, hx1, hmx⟩
            rw [heq] at hm1; obtain ⟨x2, hx2, hmx2⟩ := (mem_filter.mp hm1).2
            rwa [Option.some.inj (hmx.symm.trans hmx2)]
          · intro hx2; obtain ⟨m, hmx⟩ := h2 x hx2
            have hm2 : m ∈ pullEarly k t h t0 U2 := mem_filter.mpr ⟨mem_univ _, x, hx2, hmx⟩
            rw [← heq] at hm2; obtain ⟨x1, hx1, hmx1⟩ := (mem_filter.mp hm2).2
            rwa [Option.some.inj (hmx.symm.trans hmx1)]
        · intro S hS
          let U := S.biUnion fun m => match earlyBoardOpt k t h t0 m with | some x => {x} | none => ∅
          have hSsub := mem_powerset.mp hS
          refine ⟨U, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
          · intro x hx
            obtain ⟨m, hmS, hxm⟩ := mem_biUnion.mp hx
            obtain ⟨x', hx'occ, hmx'⟩ := (mem_filter.mp (hSsub hmS)).2
            rw [hmx'] at hxm; rw [mem_singleton.mp hxm]; exact hx'occ
          · intro x hx
            obtain ⟨m, hmS, hxm⟩ := mem_biUnion.mp hx
            obtain ⟨x', _, hmx'⟩ := (mem_filter.mp (hSsub hmS)).2
            rw [hmx'] at hxm; rw [mem_singleton.mp hxm]; exact ⟨m, hmx'⟩
          · ext m; simp only [pullEarly, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨x, hxU, hmx⟩
              obtain ⟨m', hm'S, hxm'⟩ := mem_biUnion.mp hxU
              obtain ⟨x', _, hmx'⟩ := (mem_filter.mp (hSsub hm'S)).2
              rw [hmx'] at hxm'; rw [mem_singleton.mp hxm'] at hmx
              have := earlyBoardOpt_inj t0 hmx hmx'
              rwa [this]
            · intro hmS
              obtain ⟨x', _, hmx'⟩ := (mem_filter.mp (hSsub hmS)).2
              exact ⟨x', mem_biUnion.mpr ⟨m, hmS, by rw [hmx']; exact mem_singleton_self _⟩, hmx'⟩
        · intro U hU
          simp [boardActiveRoot, (mem_filter.mp hU).2]
      rw [hpow_eq]
      refine Donor.Markers.cover sweepMarkers _ _ S_occ (by exact_mod_cast hact.1)
        (fun x => by unfold sweepMarkers; positivity) ?_
      rcases hcov_s with hd | ho | hgrid
      · left
        have hok := hocc_reach (.inl (t0, .big 0)) (fun _ => Or.inl rfl) hd
        refine ⟨.big 0, mem_inter.mpr ⟨mem_image.mpr ⟨0, mem_univ _, rfl⟩,
          mem_filter.mpr ⟨mem_univ _, Board.paid ⟨.inl (t0, .big 0), fun _ => Or.inl rfl, hok⟩,
            mem_filter.mpr ⟨mem_univ _, hd⟩, by unfold earlyBoardOpt; rw [dif_pos ⟨fun _ => Or.inl rfl, hok⟩]⟩⟩⟩
      · left
        have hok := hocc_reach (.inl (t0, .big 1)) (fun _ => Or.inr (Or.inl rfl)) ho
        refine ⟨.big 1, mem_inter.mpr ⟨mem_image.mpr ⟨1, mem_univ _, rfl⟩,
          mem_filter.mpr ⟨mem_univ _, Board.paid ⟨.inl (t0, .big 1), fun _ => Or.inr (Or.inl rfl), hok⟩,
            mem_filter.mpr ⟨mem_univ _, ho⟩, by unfold earlyBoardOpt; rw [dif_pos ⟨fun _ => Or.inr (Or.inl rfl), hok⟩]⟩⟩⟩
      · rw [if_pos hs36] at hgrid
        by_cases hbig : (sweepMarkers.big ∩ S_occ).Nonempty
        · exact Or.inl hbig
        · right
          -- Every `key ∈ Grid.occupied` maps injectively into `S_occ ∩ sweepSmall` with `segment.card = rootMarkerWeight`!
          have hcard_le : ((Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s).biUnion
              Contacts.Sieve.Later.Grid.segment).card ≤
              ∑ m ∈ S_occ ∩ sweepSmall, rootMarkerWeight m := by
            refine (Finset.card_biUnion_le).trans ?_
            let fkey : Contacts.Sieve.Later.Grid.Key → RootMarker := fun key =>
              if hvk : key.2.val ≤ 2 ^ key.1.val then (earlyMarkerCoord_surj key.1 key.2 hvk).choose else .big 0
            have hmem_occ : ∀ key ∈ Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s,
                fkey key ∈ S_occ ∩ sweepSmall ∧ (Contacts.Sieve.Later.Grid.segment key).card = rootMarkerWeight (fkey key) := by
              intro key hkey
              obtain ⟨⟨hvk, l, hmk⟩, hnotrem⟩ := (mem_filter.mp hkey).2
              set m := fkey key
              have hm_spec : m ≠ .big 0 ∧ m ≠ .big 1 ∧ earlyMarkerCoord m = (key.1.val, key.2.val) := by
                simp only [m, fkey, dif_pos hvk]
                exact (earlyMarkerCoord_surj key.1 key.2 hvk).choose_spec
              have hval_b : rawSlotValid (.inl (t0, m)) := by
                intro ht35
                refine Or.inr (Or.inr ?_)
                rw [hm_spec.2.2]
                unfold Contacts.Sieve.Later.Grid.removed at hnotrem
                constructor
                · intro heq; apply hnotrem; exact ⟨ht35, (Prod.mk.inj heq).1, Or.inl (Prod.mk.inj heq).2⟩
                · intro heq; apply hnotrem; exact ⟨ht35, (Prod.mk.inj heq).1, Or.inr (Prod.mk.inj heq).2⟩
              have hocc_m : Refresh.occupied (bundle45 k v) (rawSlotDate (.inl (t0, m))) (rawSlotSite w (.inl (t0, m))) := by
                have hdate : rawSlotDate (.inl (t0, m)) = s + 2 + key.1.val := by
                  cases m with
                  | big i => fin_cases i <;> simp_all [rawSlotDate, earlyMarkerCoord]
                  | small i => simp [rawSlotDate, hm_spec.2.2, t0]
                have hsite : rawSlotSite w (.inl (t0, m)) = Donor.markerSite w s key.1.val key.2.val := by
                  cases m with
                  | big i => fin_cases i <;> simp_all [rawSlotSite, earlyMarkerCoord]
                  | small i => simp [rawSlotSite, hm_spec.2.2, t0]
                rw [hdate, hsite]
                refine ⟨l, ?_⟩
                have hmk' := hmk.2.2
                unfold Contacts.FrameOf.atSite Geometry.orient Geometry.same at hmk'
                simp only [Bool.false_eq_true, ↓reduceIte, Refresh.outer_val] at hmk'
                have hlt : ((bundle45 k v).pos l (s + 2 + key.1.val)).val < 2049 := Fin.isLt _
                have hmod : (((bundle45 k v).pos l (s + 2 + key.1.val)).val : ℤ) % 2049 =
                    (((Donor.outerChild w s : ℤ) * 2 ^ key.1.val + 1024 + key.2.val) % 2049) := by
                  have := congrArg (· % 2049) (show ((bundle45 k v).pos l (s + 2 + key.1.val) : ℤ) -
                      (Contacts.Cover.outer w s).val * 2 ^ key.1.val ≡ 1024 + key.2.val [ZMOD 2049] from hmk')
                  -- Direct from `Geometry.same` (equality mod 2049)
                  have houter : (Contacts.Cover.outer w s).val = Donor.outerChild w s := Refresh.outer_val w s
                  rw [houter] at hmk'
                  have hmod1 : ((((bundle45 k v).pos l (s + 2 + key.1.val)).val : ℤ) -
                      (Donor.outerChild w s : ℤ) * 2 ^ key.1.val) % 2049 = (1024 + (key.2.val : ℤ)) % 2049 := hmk'
                  omega
                unfold Donor.markerSite
                exact_mod_cast (by
                  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)] at hmod
                  exact hmod)
              have hok := hocc_reach (.inl (t0, m)) hval_b hocc_m
              have hm_in_S : m ∈ S_occ := mem_filter.mpr ⟨mem_univ _,
                Board.paid ⟨.inl (t0, m), hval_b, hok⟩, mem_filter.mpr ⟨mem_univ _, hocc_m⟩,
                by unfold earlyBoardOpt; rw [dif_pos ⟨hval_b, hok⟩]⟩
              have hm_small : m ∈ sweepSmall := by
                cases m with
                | big i => exact (hbig ⟨.big i, mem_inter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hm_in_S⟩⟩).elim
                | small i => exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
              refine ⟨mem_inter.mpr ⟨hm_in_S, hm_small⟩, ?_⟩
              rw [grid_segment_card key.1 key.2 hvk, ← (earlyMarkerCoord_valid m hm_spec.1 hm_spec.2.1).2.2, hm_spec.2.2]
            have hinj_k : Set.InjOn fkey (↑(Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s)) := by
              intro k1 hk1 k2 hk2 heq
              have hvk1 := (mem_filter.mp hk1).2.1.1
              have hvk2 := (mem_filter.mp hk2).2.1.1
              have e1 : earlyMarkerCoord (fkey k1) = (k1.1.val, k1.2.val) := by
                simp only [fkey, dif_pos hvk1]; exact (earlyMarkerCoord_surj k1.1 k1.2 hvk1).choose_spec.2.2
              have e2 : earlyMarkerCoord (fkey k2) = (k2.1.val, k2.2.val) := by
                simp only [fkey, dif_pos hvk2]; exact (earlyMarkerCoord_surj k2.1 k2.2 hvk2).choose_spec.2.2
              rw [heq] at e1
              have eqp := e1.symm.trans e2
              exact Prod.ext (Fin.ext (Prod.mk.inj eqp).1) (Fin.ext (Prod.mk.inj eqp).2)
            calc ∑ key ∈ Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s,
                  (Contacts.Sieve.Later.Grid.segment key).card
                = ∑ key ∈ Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s,
                    rootMarkerWeight (fkey key) := sum_congr rfl fun key hkey => (hmem_occ key hkey).2
              _ = ∑ m ∈ (Contacts.Sieve.Later.Grid.occupied ⟨Contacts.Cover.outer w s, false⟩ (bundle45 k v) s).image fkey,
                    rootMarkerWeight m := (sum_image hinj_k).symm
              _ ≤ ∑ m ∈ S_occ ∩ sweepSmall, rootMarkerWeight m :=
                  sum_le_sum_of_subset (image_subset_iff.mpr fun key hkey => (hmem_occ key hkey).1)
          have hcov_eq : (Contacts.Wave.coverage tr.q (Contacts.SweepWaveBooks.bookOf tr.q).z
              (Contacts.SweepWaveBooks.bookOf tr.q).u (Contacts.SweepWaveBooks.bookOf tr.q).d).getD s 0 =
              (Contacts.Wave.coverage q (Contacts.SweepWaveBooks.waveZ q)
                (Contacts.SweepWaveBooks.waveU q) (Contacts.SweepWaveBooks.waveD q)).getD s 0 := by
            rw [hq]; rfl
          rw [hcov_eq]
          have hle_nat := hgrid.trans hcard_le
          have hsum_cast : (∑ m ∈ S_occ ∩ sweepSmall, sweepMarkers.weight m) =
              ((∑ m ∈ S_occ ∩ sweepSmall, rootMarkerWeight m : ℕ) : ℚ) := by
            unfold sweepMarkers; push_cast; rfl
          rw [hsum_cast]
          exact_mod_cast hle_nat
    · -- Const early root (`coeff ∅ = 1`)
      have h1 : (constRoot (Board.excess loc) (Board.excess_nn loc) _ _).coeff ∅ = 1 := by simp [constRoot]
      refine le_trans (le_of_eq h1.symm) ?_
      exact Finset.single_le_sum (fun U _ => (constRoot ..).hc U) (mem_powerset.mpr (empty_subset _))
    · -- Late root (`36 ≤ s < 44`)
      have hnot36 : ¬ s < 36 := hs36
      rw [if_neg hnot36] at hcov_s
      unfold boardLateRoot lateRoot
      rcases hcov_s with hd | ho | ⟨A, hA, hfound⟩
      · have hmem : {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inl ()), trivial, _⟩} ∈ (occupiedBoard k t r v).powerset := by
          rw [mem_powerset, singleton_subset_iff]
          exact mem_filter.mpr ⟨mem_univ _, by simpa [rawSlotDate, rawSlotSite, show 36 + (s - 36) = s by omega] using hd⟩
        refine le_trans ?_ (Finset.single_le_sum (fun U _ => lateCoeff_nonneg _ _ _ U) hmem)
        unfold lateCoeff; simp only [↓reduceIte]
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        linarith
      · have hmem : {Board.paid ⟨.inr (⟨s - 36, by omega⟩, .inr (.inl ())), trivial, _⟩} ∈ (occupiedBoard k t r v).powerset := by
          rw [mem_powerset, singleton_subset_iff]
          exact mem_filter.mpr ⟨mem_univ _, by simpa [rawSlotDate, rawSlotSite, show 36 + (s - 36) = s by omega] using ho⟩
        refine le_trans ?_ (Finset.single_le_sum (fun U _ => lateCoeff_nonneg _ _ _ U) hmem)
        unfold lateCoeff; simp only [↓reduceIte]
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        linarith
      · let U := A.image (lateTipSite k t h ⟨s - 36, by omega⟩)
        have hU_in : U ∈ (Refresh.complete w (36 + (s - 36))).image (fun A => A.image (lateTipSite k t h ⟨s - 36, by omega⟩)) :=
          mem_image.mpr ⟨A, by rwa [show 36 + (s - 36) = s by omega], rfl⟩
        have hU_sub : U ∈ (occupiedBoard k t r v).powerset := by
          rw [mem_powerset]
          intro x hx
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
          have hins := Refresh.complete_inside hA hu
          have hu_ok : u.1 < 8 ∧ u.2 < 129 ∧ 36 + (s - 36) + 2 + u.1 ≤ 45 ∧ u.2 ≤ 2 ^ u.1 := by
            have h2 : 2 ^ u.1 ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨by omega, by omega, by omega, hins.2.1⟩
          simp only [lateTipSite, dif_pos hu_ok]
          exact mem_filter.mpr ⟨mem_univ _, by
            simpa [rawSlotDate, rawSlotSite, show 36 + (s - 36) = s by omega] using hfound u hu⟩
        refine le_trans ?_ (Finset.single_le_sum (fun U _ => lateCoeff_nonneg _ _ _ U) hU_sub)
        unfold lateCoeff; simp only [hU_in, ↓reduceIte]
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        have : (0 : ℚ) ≤ (if _ then 1 else 0) := by split_ifs <;> norm_num
        linarith
    · omega
  -- Finish by induction on `L` (exact analog of `Donor.covered_of_order`)
  clear hrev
  induction L with
  | nil => trivial
  | cons s rest ih =>
    obtain ⟨hpast, hrest_sort⟩ := List.pairwise_cons.mp hsorted
    rw [List.map_cons, Donor.covered]
    refine ⟨hhit s (by simp), ih hrest_sort (fun s' hs' => hmem_paid s' (by simp [hs']))
      (fun s' hs' => hhit s' (by simp [hs'])), ?_⟩
    intro U _ hU B hB
    have hlat : ∀ x ∈ U, boardSlotRoot x = s ∧ ∃ b : SweepSlot k, x = Board.paid b := fun x hx =>
      ⟨howner s (hmem_paid s (by simp)).2 x ⟨U, hU, hx⟩, hown_paid s (hmem_paid s (by simp)).2 x ⟨U, hU, hx⟩⟩
    have hearl : ∀ x ∈ B, boardSlotRoot x < s ∧ ∃ b : SweepSlot k, x = Board.paid b := by
      intro x hx
      obtain ⟨v', hv', hown⟩ := Donor.realized_owner _ _ _ hB x hx
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hv'
      exact ⟨by rw [howner s' (hmem_paid s' (by simp [hs'])).2 x hown]; exact hpast s' hs',
        hown_paid s' (hmem_paid s' (by simp [hs'])).2 x hown⟩
    constructor
    · exact disjoint_left.mpr fun x hxB hxU => (hearl x hxB).1.ne (hlat x hxU).1
    · intro x hxU y hyBU helig
      rcases mem_union.mp hyBU with hyB | hyU
      · have hlt := hdir x y helig (hlat x hxU).2 (hearl y hyB).2
        rw [(hlat x hxU).1] at hlt
        exact (hearl y hyB).1.not_ge hlt.le
      · have hlt := hdir x y helig (hlat x hxU).2 (hlat y hyU).2
        rw [(hlat x hxU).1, (hlat y hyU).1] at hlt
        exact lt_irrefl _ hlt

/-! ## 5. Per-history `nameBudget` and `positionMass` bound -/

theorem sweep_nameBudget {q h : ℕ} (k : Fin 3) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → UnionLaw.Shift) (r : Ticket) (sp : SweepParams) (tr : TripleCertData)
    (hq46 : 46 ≤ q) (hS : S.card = (t.state 0).1.val)
    (hk : tr.k = k.val) (hq : tr.q = q)
    (hpeak : ∀ z : Fin 9, t.adjust k z ≤ tr.e)
    (hpass : ∀ M : Fin 11 → FirstCover.Miss, Tariff.passing 44 t M)
    (hsel : checkTripleSelection tr = true)
    (hdag : checkTripleTransferDAG tr sp = true) :
    (sweepTariff sp).nameBudget k q 44 t h r .normal 1 (sweepWeights k t S δ r) (fun _ _ => none) := by
  intro x M _
  let p := sweepTariff sp
  let w := Event.path k r
  -- Check whether every arrival run `u : Extras t .normal` is reachable (`1024 < width * 2^start`)
  by_cases harr_reach : ∀ u : Extras t .normal,
      1024 < Event.width k * 2 ^ (p.runPoint k t r .normal x (.inr (.inl u))).start
  · -- Main case: all arrival runs reachable; apply `Donor.mass_cover` + `sweep_row_count` + `row_lift` + `sink_budget`!
    rw [p.net_total k t r .normal x q 44 h M 1, ← hS]
    let endSite : Fin h → ℕ := Tariff.guardSource w δ
    let loc := Board.locations x Empty.elim (sweepOrdinary k w) endSite Empty.elim r
    let us := paidSweepRoots w loc tr M
    let P := sweepBoardP p r x tr sp
    -- Index set `I` of all live `(v, ord, g)` triples
    let I : Finset ((Fin q → Donor.Tape45 (Event.width k)) ×
        ((z : Fin 11) → Naming q t .normal z) × (Fin h → Fin q)) :=
      univ.filter fun u =>
        InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (u.1 l).1) = S ∧
        Refresh.tapeCounts (bundle45 k u.1) w t ∧
        sweepCovered45 (bundle45 k u.1) w M ∧
        u.2.1 ∈ p.nameSet k q t r .normal (fun (_ : Unit) _ => none) x u.1 () ∧
        UnionLaw.positioned (Refresh.relSites k (r, u.1)) 0 u.2.2 δ
    have hlhs_eq : p.nameMass k q t r .normal (sweepWeights k t S δ r) (fun _ _ => none) x M =
        ∑ u ∈ I, (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ) := by
      unfold Tariff.nameMass sweepWeights
      simp only [Fintype.sum_unique]
      rw [show (∑ u ∈ I, (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ)) =
          ∑ v : Fin q → Donor.Tape45 (Event.width k),
            ∑ ord ∈ p.nameSet k q t r .normal (fun (_ : Unit) _ => none) x v (),
              if InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
                  Refresh.tapeCounts (bundle45 k v) w t ∧ sweepCovered45 (bundle45 k v) w M then
                ((univ.filter fun g : Fin h → Fin q =>
                  UnionLaw.positioned (Refresh.relSites k (r, v)) 0 g δ).card : ℚ) /
                  (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ)
              else 0 by
        simp only [I, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun ord _ => ?_
        by_cases h1 : InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
            Refresh.tapeCounts (bundle45 k v) w t ∧ sweepCovered45 (bundle45 k v) w M
        · by_cases h2 : ord ∈ p.nameSet k q t r .normal (fun (_ : Unit) _ => none) x v ()
          · simp [h1, h2, sum_const, div_eq_mul_inv]
          · simp [h1, h2]
        · simp [h1]]
    rw [hlhs_eq]
    -- Apply `Donor.mass_cover` with `R := Board.sinks` and `T u := occupiedBoard k t r u.1 ∪ Board.sinks`
    let T := fun u : (Fin q → Donor.Tape45 (Event.width k)) ×
        ((z : Fin 11) → Naming q t .normal z) × (Fin h → Fin q) =>
      occupiedBoard k t r u.1 ∪ Board.sinks
    have hcover := Donor.mass_cover (Board.eligible loc) us.reverse I
      (fun _ => (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ))
      T Board.sinks (fun _ _ => by positivity) ?_ (fun _ _ => subset_union_right) ?_
    · refine hcover.trans ?_
      -- Bound `contactMass` for each `A : Finset (SweepBoard k t h)` by `Retained.Prefix.share * Board.bill ... A`
      have hcm_le : ∀ A : Finset (SweepBoard k t h),
          Donor.contactMass us.reverse I
            (fun _ => (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ))
            T Board.sinks A ≤
          Retained.Prefix.share (Event.width k) q S.card *
            Board.bill x Empty.elim (sweepOrdinary k w) endSite Empty.elim r q tr.e Empty.elim A := by
        intro A
        by_cases hA_ok : Disjoint A Board.sinks ∧ ∃ u ∈ I, Donor.realizable (T u) us.reverse A
        · obtain ⟨hdisj, u0, hu0I, hreal0⟩ := hA_ok
          -- Every `z ∈ A` is `Board.paid b` for some `b : SweepSlot k`, and `b ↦ (rawSlotDate b.1, rawSlotSite w b.1)` is injective!
          have hA_paid : ∀ z ∈ A, ∃ b : SweepSlot k, z = Board.paid b := by
            intro z hz
            obtain ⟨v', hv', hown⟩ := Donor.realized_owner (T u0) us.reverse A hreal0 z hz
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv')
            have hs44 : s' < 44 := List.mem_range.mp (List.mem_filter.mp hs').1
            rcases hown with ⟨U, hU, hzU⟩
            unfold sweepRootAt at hU
            split_ifs at hU with hs36 hact
            · unfold boardActiveRoot at hU; split_ifs at hU with hall
              · obtain ⟨m, hmx⟩ := hall z hzU; unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
                exact ⟨_, (Option.some.inj hmx).symm⟩
              · exact (hU rfl).elim
            · unfold constRoot at hU; split_ifs at hU with hUe
              · subst hUe; exact (Finset.notMem_empty _ hzU).elim
              · exact (hU rfl).elim
            · unfold boardLateRoot lateRoot lateCoeff at hU
              by_cases h1 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inl ()), trivial, _⟩}
              · rw [h1, mem_singleton] at hzU; exact ⟨_, hzU⟩
              by_cases h2 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
              · rw [h2, mem_singleton] at hzU; exact ⟨_, hzU⟩
              have h3 : U ∈ (Refresh.complete w (36 + (s' - 36))).image (fun A => A.image (lateTipSite k t h ⟨s' - 36, by omega⟩)) := by
                by_contra hn; simp [h1, h2, hn] at hU
              obtain ⟨A', _, rfl⟩ := mem_image.mp h3; obtain ⟨u', _, rfl⟩ := mem_image.mp hzU
              unfold lateTipSite; split_ifs <;> exact ⟨_, rfl⟩
          -- Build `A_sites : Finset (ℕ × ℕ) := A.image toPair`; by `rawSlot_pair_inj`, `toPair` is injective on `A`!
          let toPair : SweepBoard k t h → ℕ × ℕ := fun z =>
            match z with
            | .inl (.inr (.inl b)) => (rawSlotDate b.1, rawSlotSite w b.1)
            | _ => (0, 0)
          let A_sites : Finset (ℕ × ℕ) := A.image toPair
          have hpair_inj : Set.InjOn toPair (↑A) := by
            intro z1 hz1 z2 hz2 heq
            obtain ⟨b1, rfl⟩ := hA_paid z1 hz1
            obtain ⟨b2, rfl⟩ := hA_paid z2 hz2
            simp only [toPair, Board.paid, Prod.mk.injEq] at heq
            have hb : b1.1 = b2.1 := rawSlot_pair_inj w b1.2.1 b2.2.1 heq.1 heq.2
            exact congrArg Board.paid (Subtype.ext hb)
          have hmem_sites : ∀ v ∈ A_sites, ∃ b : SweepSlot k, Board.paid b ∈ A ∧
              v = (rawSlotDate b.1, rawSlotSite w b.1) := by
            intro v hv
            obtain ⟨z, hzA, rfl⟩ := mem_image.mp hv
            obtain ⟨b, rfl⟩ := hA_paid z hzA
            exact ⟨b, hzA, rfl⟩
          let fEmb : ↥A_sites ↪ SweepSlot k :=
            ⟨fun v => (hmem_sites v.1 v.2).choose, fun v1 v2 heq => by
              have h1 := (hmem_sites v1.1 v1.2).choose_spec.2
              have h2 := (hmem_sites v2.1 v2.2).choose_spec.2
              rw [heq] at h1
              exact Subtype.ext (h1.trans h2.symm)⟩
          have hsources : Board.sources (t := t) (c := .normal) (N := Empty) (h := h)
              (Function.Embedding.refl Empty) fEmb = A := by
            ext z
            simp only [Board.sources, Finset.image_empty, empty_union, mem_image, mem_univ, true_and]
            constructor
            · rintro ⟨v, rfl⟩; exact (hmem_sites v.1 v.2).choose_spec.1
            · intro hzA
              obtain ⟨b, rfl⟩ := hA_paid z hzA
              have hv : (rawSlotDate b.1, rawSlotSite w b.1) ∈ A_sites :=
                mem_image.mpr ⟨Board.paid b, hzA, rfl⟩
              refine ⟨⟨(rawSlotDate b.1, rawSlotSite w b.1), hv⟩, ?_⟩
              have hs := (hmem_sites _ hv).choose_spec
              have hb : (hmem_sites _ hv).choose.1 = b.1 :=
                rawSlot_pair_inj w (hmem_sites _ hv).choose.2.1 b.2.1
                  (Prod.mk.inj hs.2.symm).1 (Prod.mk.inj hs.2.symm).2
              exact congrArg Board.paid (Subtype.ext hb)
          -- Construct the finite set `D : Finset (RowData k q h t .normal Unit (↥A_sites) Empty)`
          -- injecting from `{u ∈ I | A ⊆ occupiedBoard k t r u.1}`
          let I_A := I.filter fun u => A ⊆ occupiedBoard k t r u.1
          have hcm_eq : Donor.contactMass us.reverse I
              (fun _ => (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ))
              T Board.sinks A ≤
              (I_A.card : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ) := by
            unfold Donor.contactMass
            rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_div, sum_filter]
            refine sum_le_sum fun u _ => ?_
            by_cases hsub : A ⊆ occupiedBoard k t r u.1
            · rw [if_pos hsub]
              split_ifs <;> simp
            · have hnot : ¬ (A ∪ Board.sinks ⊆ T u) := by
                intro hle; apply hsub; intro z hzA
                have hzT := hle (mem_union_left _ hzA)
                rcases mem_union.mp hzT with h1 | h2
                · exact h1
                · exact (disjoint_left.mp hdisj hzA h2).elim
              simp [hnot, hsub]
          refine hcm_eq.trans ?_
          -- Map each `u ∈ I_A` to a `RowData` element via `Classical.choose` on `occupied`
          have hpick : ∀ u ∈ I_A, ∀ v : ↥A_sites,
              ∃ l : Fin q, ((paths45 k u.1 l).site v.1.1).val = v.1.2 := by
            intro u hu v
            have hAsub := (mem_filter.mp hu).2
            have hb := (hmem_sites v.1 v.2).choose_spec
            have hocc := (mem_filter.mp (hAsub hb.1)).2
            simpa [hb.2, bundle45] using hocc
          let toRow : ((Fin q → Donor.Tape45 (Event.width k)) ×
              ((z : Fin 11) → Naming q t .normal z) × (Fin h → Fin q)) →
              RowData k q h t .normal Unit (↥A_sites) Empty := fun u =>
            if hu : u ∈ I_A then
              ((u.1, (), u.2.2, u.2.1), (fun v => (hpick u hu v).choose), Function.Embedding.ofIsEmpty)
            else
              ((u.1, (), u.2.2, u.2.1), (fun _ => ⟨0, by omega⟩), Function.Embedding.ofIsEmpty)
          have hinj_row : Set.InjOn toRow (↑I_A) := by
            intro u1 hu1 u2 hu2 heq
            simp only [toRow, dif_pos hu1, dif_pos hu2, Prod.mk.injEq] at heq
            exact Prod.ext heq.1.1 (Prod.ext heq.1.2.2.2 heq.1.2.2.1)
          let D := I_A.image toRow
          have hcard_eq : (I_A.card : ℚ) = (D.card : ℚ) := by
            exact_mod_cast (card_image_of_injOn hinj_row).symm
          rw [hcard_eq]
          -- Apply `sweep_row_count` + `Tariff.row_lift`!
          have hgeom : PositionedSites w A_sites Empty.elim Empty.elim endSite := by
            refine ⟨fun e => Empty.elim e, fun v hv => ?_, guardSource_distant w δ⟩
            have hb := (hmem_sites v hv).choose_spec
            rw [hb.2]
            have hpl := rawSlot_placed w (hmem_sites v hv).choose.1 (hmem_sites v hv).choose.2.1
            exact ⟨hpl.2.2.2, rawSlot_ne_arrivalSite w _ (hmem_sites v hv).choose.2.1,
              rawSlot_normalTarget w _ (hmem_sites v hv).choose.2.1⟩
          -- Every `v ∈ A_sites` with `v.1 = 45` is a `retainedTip` from a late root (`36 ≤ s < 44`)!
          have htip45 : ∀ v : ↥A_sites, v.1.1 = 45 →
              ∃ s i x0, 36 ≤ s ∧ s + 2 + i = 45 ∧ Donor.retainedTip (w.dir s) i x0 ∧
                v.1.2 = Donor.markerSite w s i x0 := by
            intro v hv45
            have hb := (hmem_sites v.1 v.2).choose_spec
            set b := (hmem_sites v.1 v.2).choose
            have hdate45 : rawSlotDate b.1 = 45 := by rw [← (Prod.mk.inj hb.2).1]; exact hv45
            obtain ⟨v', hv', hown⟩ := Donor.realized_owner (T u0) us.reverse A hreal0 (Board.paid b) hb.1
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv')
            have hs44 : s' < 44 := List.mem_range.mp (List.mem_filter.mp hs').1
            rcases hown with ⟨U, hU, hbz⟩
            unfold sweepRootAt at hU
            split_ifs at hU with hs36 hact
            · exfalso
              unfold boardActiveRoot at hU; split_ifs at hU with hall
              · obtain ⟨m, hmx⟩ := hall _ hbz; unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
                have heq := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Option.some.inj hmx))))
                rw [← heq] at hdate45
                have hpl := rawSlot_placed w (.inl (⟨s', hs36⟩, m)) hok.1
                simp [rawSlotRoot] at hpl; omega
              · exact hU rfl
            · unfold constRoot at hU; split_ifs at hU with hUe
              · subst hUe; exact (Finset.notMem_empty _ hbz).elim
              · exact (hU rfl).elim
            · unfold boardLateRoot lateRoot lateCoeff at hU
              by_cases h1 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inl ()), trivial, _⟩}
              · exfalso; rw [h1, mem_singleton] at hbz
                have heq := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hbz)))
                rw [heq] at hdate45; simp [rawSlotDate] at hdate45; omega
              by_cases h2 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
              · exfalso; rw [h2, mem_singleton] at hbz
                have heq := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hbz)))
                rw [heq] at hdate45; simp [rawSlotDate] at hdate45; omega
              have h3 : U ∈ (Refresh.complete w (36 + (s' - 36))).image (fun A => A.image (lateTipSite k t h ⟨s' - 36, by omega⟩)) := by
                by_contra hn; simp [h1, h2, hn] at hU
              obtain ⟨A', hA', rfl⟩ := mem_image.mp h3
              obtain ⟨u', hu', hzu⟩ := mem_image.mp hbz
              have hA'' : A' ∈ Refresh.complete w s' := by simpa [show 36 + (s' - 36) = s' by omega] using hA'
              have hins := Refresh.complete_inside hA'' hu'
              have hu_ok : u'.1 < 8 ∧ u'.2 < 129 ∧ 36 + (s' - 36) + 2 + u'.1 ≤ 45 ∧ u'.2 ≤ 2 ^ u'.1 := by
                have h2p : 2 ^ u'.1 ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega)
                exact ⟨by omega, by omega, by omega, hins.2.1⟩
              simp only [lateTipSite, dif_pos hu_ok] at hzu
              have heq := Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hzu)))
              rw [← heq] at hdate45
              simp only [rawSlotDate, show 36 + (s' - 36) = s' by omega] at hdate45
              refine ⟨s', u'.1, u'.2, by omega, hdate45, hins.2.2 hdate45, ?_⟩
              rw [(Prod.mk.inj hb.2).2, ← heq]
              simp [rawSlotSite, show 36 + (s' - 36) = s' by omega]
          have hrc := sweep_row_count (p := p) (x := x) (S := S) (r := r) (A := A_sites)
            Empty.elim Empty.elim endSite ⟨0, by omega⟩ (fun _ _ => none) Empty.elim (fun _ e => Empty.elim e)
            D (fun e => Empty.elim e) tr.e (by omega) hpeak ?_ ?_ (fun _ _ _ _ _ => Subsingleton.elim _ _)
          · refine hrc.trans (mul_le_mul_of_nonneg_left ?_ (by unfold Retained.Prefix.share; positivity))
            have hrl := Tariff.row_lift (p := p) (x := x) (S := S) (r := r) (A := A_sites)
              Empty.elim Empty.elim endSite ⟨0, by omega⟩ (fun _ _ => none) Empty.elim (fun _ e => Empty.elim e)
              (fun e => Empty.elim e) tr.e r S (Function.Embedding.refl Empty) fEmb
              Empty.elim (sweepOrdinary k w) Empty.elim (fun e => Empty.elim e)
              (fun v => by
                have hb := (hmem_sites v.1 v.2).choose_spec.2
                simp [sweepOrdinary, fEmb, hb])
              (fun e => Empty.elim e)
            rw [hsources] at hrl
            exact hrl
          · intro _
            have hD_mem : ∀ i ∈ D, ∃ u ∈ I_A, toRow u = i := fun i hi => mem_image.mp hi
            refine ⟨Tariff.valid_rows Empty.elim Empty.elim endSite ⟨0, by omega⟩ (fun _ _ => none)
              Empty.elim (fun _ e => Empty.elim e) D hgeom (fun e => Empty.elim e) ?_
              (fun _ _ e => Empty.elim e) ?_ ?_ (fun _ _ e => Empty.elim e) ?_
              (fun a => (FirstCover.Cases.normal_no_fixed a).elim)
              (fun e => Empty.elim e) (fun _ _ e => Empty.elim e),
              Tariff.layout_rows Empty.elim Empty.elim endSite ⟨0, by omega⟩ (fun _ _ => none)
              Empty.elim (fun _ e => Empty.elim e) D hgeom (fun e => Empty.elim e) ?_ ?_
              (fun e => Empty.elim e)⟩
            · -- `active`
              intro i hi
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              have huI := (mem_filter.mp hu).1
              have hcond := (mem_filter.mp huI).2
              simp only [toRow, dif_pos hu]
              exact p.active_of_names k t r S .normal (fun _ _ => none) x u.1 () u.2.1 hcond.2.2.2.1
                (by intro l0; rw [← hcond.1]; simp [InteriorFold.Bands.Boundary.centerSet])
                hcond.2.1 (fun z => ⟨fun _ h => by contradiction, rfl⟩)
            · -- `ordinary`
              intro i hi v
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              simp only [toRow, dif_pos hu]
              exact (hpick u hu v).choose_spec
            · -- `guards`
              intro i hi g
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              have hpos := (mem_filter.mp (mem_filter.mp hu).1).2.2.2.2
              simp only [toRow, dif_pos hu]
              have hg := hpos.2 g
              rw [zero_add, sub_eq_iff_eq_add] at hg
              exact congrArg Fin.val hg
            · -- `separate`: `(observationDate, obs)` injective on `Observations Empty (↥A_sites) h`
              intro i hi z1 z2 heq
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              have hpos := (mem_filter.mp (mem_filter.mp hu).1).2.2.2.2
              simp only [toRow, dif_pos hu, Prod.mk.injEq] at heq
              rcases z1 with e | v1 | g1 <;> rcases z2 with e2 | v2 | g2
              · exact Empty.elim e
              · exact Empty.elim e
              · exact Empty.elim e
              · exact Empty.elim e2
              · have h1 := (hpick u hu v1).choose_spec
                have h2 := (hpick u hu v2).choose_spec
                change v1.1.1 = v2.1.1 at heq.1
                change (hpick u hu v1).choose = (hpick u hu v2).choose at heq.2
                rw [heq.1, heq.2] at h1
                exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Prod.ext heq.1 (h1.symm.trans h2)))
              · exfalso
                change v1.1.1 = 44 at heq.1
                change (hpick u hu v1).choose = u.2.2 g2 at heq.2
                have h1 := (hpick u hu v1).choose_spec
                rw [heq.1, heq.2] at h1
                have hg := hpos.2 g2
                rw [zero_add, sub_eq_iff_eq_add] at hg
                have hgv : ((paths45 k u.1 (u.2.2 g2)).site 44).val = Tariff.guardSource w δ g2 := congrArg Fin.val hg
                have hveq : v1.1.2 = Tariff.guardSource w δ g2 := h1.symm.trans hgv
                obtain ⟨g0, hg0, hgs⟩ := guardSource_offset w δ g2
                have hb := (hmem_sites v1.1 v1.2).choose_spec
                have h44 : rawSlotDate (hmem_sites v1.1 v1.2).choose.1 = 44 := by rw [← (Prod.mk.inj hb.2).1]; exact heq.1
                have hneq := rawSlot_ne_guard w _ (hmem_sites v1.1 v1.2).choose.2.1 h44 g0 hg0
                rw [← (Prod.mk.inj hb.2).2, hveq, hgs] at hneq
                exact hneq rfl
              · exact Empty.elim e2
              · exfalso
                change 44 = v2.1.1 at heq.1
                change u.2.2 g1 = (hpick u hu v2).choose at heq.2
                have h2 := (hpick u hu v2).choose_spec
                rw [← heq.1, ← heq.2] at h2
                have hg := hpos.2 g1
                rw [zero_add, sub_eq_iff_eq_add] at hg
                have hgv : ((paths45 k u.1 (u.2.2 g1)).site 44).val = Tariff.guardSource w δ g1 := congrArg Fin.val hg
                have hveq : v2.1.2 = Tariff.guardSource w δ g1 := h2.symm.trans hgv
                obtain ⟨g0, hg0, hgs⟩ := guardSource_offset w δ g1
                have hb := (hmem_sites v2.1 v2.2).choose_spec
                have h44 : rawSlotDate (hmem_sites v2.1 v2.2).choose.1 = 44 := by rw [← (Prod.mk.inj hb.2).1]; exact heq.1.symm
                have hneq := rawSlot_ne_guard w _ (hmem_sites v2.1 v2.2).choose.2.1 h44 g0 hg0
                rw [← (Prod.mk.inj hb.2).2, hveq, hgs] at hneq
                exact hneq rfl
              · change u.2.2 g1 = u.2.2 g2 at heq.2
                exact congrArg (Sum.inr ∘ Sum.inr) (hpos.1 heq.2)
            · -- `center`: centered label at turn 44 cannot hit a turn-45 `retainedTip`!
              intro i hi v hcen
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              by_contra hgt
              have h45 : v.1.1 = 45 := by have := (hgeom.ordinary v.1 v.2).1; omega
              obtain ⟨s, i0, x0, hs36, hdate45, hret, hvsite⟩ := htip45 v h45
              simp only [toRow, dif_pos hu] at hcen
              have hhit := (hpick u hu v).choose_spec
              rw [h45, hvsite] at hhit
              apply Donor.protected_tip_miss w (a := s) (i := i0) (x := x0)
                (src := ((paths45 k u.1 (hpick u hu v).choose).site 44).val) (g := 0)
                (by omega) hs36 hret (Or.inl rfl) (by rw [hcen, Nat.add_zero])
              refine ⟨fun _ => (paths45 k u.1 (hpick u hu v).choose).dir 44, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
              unfold Donor.endpoint Donor.encode
              have hstep : ((paths45 k u.1 (hpick u hu v).choose).site 45).val =
                  (2 * ((paths45 k u.1 (hpick u hu v).choose).site 44).val +
                    ((paths45 k u.1 (hpick u hu v).choose).dir 44).toNat) % 2049 := by
                rw [(paths45 k u.1 (hpick u hu v).choose).follows]; rfl
              have heq' := congrArg (· % 2049) hhit
              rw [hstep, Nat.mod_mod] at heq'
              simpa [mul_comm, Finset.sum_const, Finset.card_univ] using heq'
            · -- `guarded`: guard label at turn 44 cannot hit a turn-45 `retainedTip`!
              intro i hi g v heq_l
              obtain ⟨u, hu, rfl⟩ := hD_mem i hi
              have hpos := (mem_filter.mp (mem_filter.mp hu).1).2.2.2.2
              by_contra hgt
              have h45 : v.1.1 = 45 := by have := (hgeom.ordinary v.1 v.2).1; omega
              obtain ⟨s, i0, x0, hs36, hdate45, hret, hvsite⟩ := htip45 v h45
              simp only [toRow, dif_pos hu] at heq_l
              have hhit := (hpick u hu v).choose_spec
              rw [h45, hvsite, ← heq_l] at hhit
              have hg := hpos.2 g
              rw [zero_add, sub_eq_iff_eq_add] at hg
              have hgv : ((paths45 k u.1 (u.2.2 g)).site 44).val = Tariff.guardSource w δ g := congrArg Fin.val hg
              obtain ⟨g0, hg0, hgs⟩ := guardSource_offset w δ g
              apply Donor.protected_tip_miss w (a := s) (i := i0) (x := x0)
                (src := ((paths45 k u.1 (u.2.2 g)).site 44).val) (g := g0)
                (by omega) hs36 hret (Or.inr hg0) (by rw [hgv, hgs]; exact Nat.mod_mod _ _)
              refine ⟨fun _ => (paths45 k u.1 (u.2.2 g)).dir 44, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
              unfold Donor.endpoint Donor.encode
              have hstep : ((paths45 k u.1 (u.2.2 g)).site 45).val =
                  (2 * ((paths45 k u.1 (u.2.2 g)).site 44).val +
                    ((paths45 k u.1 (u.2.2 g)).dir 44).toNat) % 2049 := by
                rw [(paths45 k u.1 (u.2.2 g)).follows]; rfl
              have heq' := congrArg (· % 2049) hhit
              rw [hstep, Nat.mod_mod] at heq'
              simpa [mul_comm, Finset.sum_const, Finset.card_univ] using heq'
          · intro i hi
            obtain ⟨u, hu, rfl⟩ := hD_mem i hi
            have hS_eq := (mem_filter.mp (mem_filter.mp hu).1).2.1
            simp only [toRow, dif_pos hu]
            intro l0; rw [← hS_eq]; simp [InteriorFold.Bands.Boundary.centerSet]
        · have hzero : Donor.contactMass us.reverse I
              (fun _ => (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ))
              T Board.sinks A = 0 := by
            unfold Donor.contactMass
            refine sum_eq_zero fun u hu => ?_
            split_ifs with hcond
            · exact (hA_ok ⟨hcond.1, u, hu, hcond.2.1⟩).elim
            · rw [zero_mul]
          rw [hzero]
          exact mul_nonneg (by unfold Retained.Prefix.share; positivity) (Board.bill_nn ..)
      have hint := Donor.integrate_le_sum (Board.eligible loc) us.reverse ({()} : Finset Unit)
        (fun _ => Retained.Prefix.share (Event.width k) q S.card)
        (Donor.contactMass us.reverse I (fun _ => (1 : ℚ) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ)) T Board.sinks)
        (fun _ A => Board.bill x Empty.elim (sweepOrdinary k w) endSite Empty.elim r q tr.e Empty.elim A)
        (fun A => by simpa [mul_comm] using hcm_le A)
      simp only [sum_singleton] at hint
      refine hint.trans ?_
      rw [mul_comm _ (Retained.Prefix.share (Event.width k) q S.card)]
      refine mul_le_mul_of_nonneg_left ?_ (by unfold Retained.Prefix.share; positivity)
      have hflat := Donor.flat_le (Board.eligible loc)
        (Board.base k q tr.e Empty.elim loc Empty.elim (Reads.runRank t .normal (p.runPoint k t r .normal x)))
        (Board.excess loc) us.reverse (Board.base_nn ..) (fun v hv => by
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
          unfold sweepRootAt; split_ifs <;> rfl) Board.sinks
      rw [List.reverse_reverse] at hflat
      have hunres := Donor.unresolved_bound (sweepAllRoots w loc tr)
        (Board.base k q tr.e Empty.elim loc Empty.elim (Reads.runRank t .normal (p.runPoint k t r .normal x)))
        P (Board.base_nn ..)
        (sweepBoard_price r sp tr x endSite (guardSource_distant w δ) hk hq hq46 hdag harr_reach)
        (sweepRoot_select p r x loc tr sp hsel)
        (paidSweepRoots_sublist w loc tr M) Board.sinks
      refine (hflat.trans hunres).trans ?_
      have hprod := paidSweepRoots_prod_le w loc tr sp M hdag
      have hsink := Board.sink_budget r x 44 M P (by trivial) (hpass M) (sweepTariff_price_44 sp k)
        (sweepBoardP_nonneg p r x tr sp)
        (fun i => by simp [P, sweepBoardP, Board.sink, p, sweepTariff_terminalRate])
        (fun a => le_rfl)
        (fun n => Empty.elim n)
        1 1 zero_le_one (by
          have hfx : Fintype.card (Fixed .normal) = 0 :=
            Fintype.card_eq_zero_iff.mpr ⟨FirstCover.Cases.normal_no_fixed⟩
          simp [hfx])
      have hplain_nn : 0 ≤ Donor.plain P Board.sinks :=
        prod_nonneg fun z _ => sweepBoardP_nonneg p r x tr sp z
      calc ((us.map Donor.Root.H).prod * Donor.plain P Board.sinks)
          ≤ (∏ s : ↥(paidDates 44 M .normal), (p.rates k).price s.val) * Donor.plain P Board.sinks :=
            mul_le_mul_of_nonneg_right hprod hplain_nn
        _ = 1 * (∏ s : ↥(paidDates 44 M .normal), (p.rates k).price s.val) * Donor.plain P Board.sinks := by ring
        _ ≤ _ := hsink
    · -- `ok`: `covered` on `T u = occupiedBoard ∪ Board.sinks`
      intro u hu
      have hcov := sweep_covered_of_45 k t r loc (fun _ => rfl) tr hq M u.1 (mem_filter.mp hu).2.2.2.1
      have hmono : ∀ (vs : List (Donor.Root (SweepBoard k t h))),
          (∀ v ∈ vs, ∀ U, v.coeff U ≠ 0 → ∀ z ∈ U, z ∉ Board.sinks) →
          Donor.covered (Board.eligible loc) (occupiedBoard k t r u.1) vs →
          Donor.covered (Board.eligible loc) (T u) vs := by
        intro vs
        induction vs with
        | nil => intro _ _; trivial
        | cons v vs ih =>
          intro hdisj hcv
          rw [Donor.covered] at hcv ⊢
          refine ⟨hcv.1.trans (sum_le_sum_of_subset_of_nonneg (powerset_mono subset_union_left)
            fun U _ _ => v.hc U), ih (fun v' hv' => hdisj v' (List.mem_cons_of_mem _ hv')) hcv.2.1, ?_⟩
          intro U hU hU0 B hB
          have hU_occ : U ⊆ occupiedBoard k t r u.1 := fun z hz => by
            rcases mem_union.mp (hU hz) with h1 | h2
            · exact h1
            · exact (hdisj v (by simp) U hU0 z hz h2).elim
          have hB_occ : Donor.realizable (occupiedBoard k t r u.1) vs B := by
            clear hcv hU hU0 hU_occ
            induction vs generalizing B with
            | nil => exact hB
            | cons v' vs' ih2 =>
              obtain ⟨U', B', hU', hU'0, hB', rfl⟩ := hB
              refine ⟨U', B', fun z hz => ?_, hU'0, ih2 (fun w hw => hdisj w (by simp [hw])) hB', rfl⟩
              rcases mem_union.mp (hU' hz) with h1 | h2
              · exact h1
              · exact (hdisj v' (by simp) U' hU'0 z hz h2).elim
          exact hcv.2.2 U hU_occ hU0 B hB_occ
      refine hmono us.reverse ?_ hcov
      intro v hv U hU0 z hzU hzS
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      have hs44 : s' < 44 := List.mem_range.mp (List.mem_filter.mp hs').1
      have hpaid : ∃ b : SweepSlot k, z = Board.paid b := by
        unfold sweepRootAt at hU0; split_ifs at hU0 with hs36 hact
        · unfold boardActiveRoot at hU0; split_ifs at hU0 with hall
          · obtain ⟨m, hmx⟩ := hall z hzU; unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
            exact ⟨_, (Option.some.inj hmx).symm⟩
          · exact (hU0 rfl).elim
        · unfold constRoot at hU0; split_ifs at hU0 with hUe
          · subst hUe; exact (Finset.notMem_empty _ hzU).elim
          · exact (hU0 rfl).elim
        · unfold boardLateRoot lateRoot lateCoeff at hU0
          by_cases h1 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inl ()), trivial, _⟩}
          · rw [h1, mem_singleton] at hzU; exact ⟨_, hzU⟩
          by_cases h2 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
          · rw [h2, mem_singleton] at hzU; exact ⟨_, hzU⟩
          have h3 : U ∈ (Refresh.complete w (36 + (s' - 36))).image (fun A => A.image (lateTipSite k t h ⟨s' - 36, by omega⟩)) := by
            by_contra hn; simp [h1, h2, hn] at hU0
          obtain ⟨A', _, rfl⟩ := mem_image.mp h3; obtain ⟨u', _, rfl⟩ := mem_image.mp hzU
          unfold lateTipSite; split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨b, rfl⟩ := hpaid
      obtain ⟨s0, _, hs0⟩ := mem_image.mp hzS
      cases s0 <;> simp [Board.sink, Board.paid] at hs0
    · -- `outside`: `Disjoint A Board.sinks` for any `realizable (T u) us.reverse A`
      intro u _ A hreal
      refine disjoint_left.mpr fun z hzA hzS => ?_
      obtain ⟨v', hv', hown⟩ := Donor.realized_owner (T u) us.reverse A hreal z hzA
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv')
      obtain ⟨U, hU, hzU⟩ := hown
      have hpaid : ∃ b : SweepSlot k, z = Board.paid b := by
        unfold sweepRootAt at hU; split_ifs at hU with hs36 hact
        · unfold boardActiveRoot at hU; split_ifs at hU with hall
          · obtain ⟨m, hmx⟩ := hall z hzU; unfold earlyBoardOpt at hmx; split_ifs at hmx with hok
            exact ⟨_, (Option.some.inj hmx).symm⟩
          · exact (hU rfl).elim
        · unfold constRoot at hU; split_ifs at hU with hUe
          · subst hUe; exact (Finset.notMem_empty _ hzU).elim
          · exact (hU rfl).elim
        · unfold boardLateRoot lateRoot lateCoeff at hU
          by_cases h1 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inl ()), trivial, _⟩}
          · rw [h1, mem_singleton] at hzU; exact ⟨_, hzU⟩
          by_cases h2 : U = {Board.paid ⟨.inr (⟨s' - 36, by omega⟩, .inr (.inl ())), trivial, _⟩}
          · rw [h2, mem_singleton] at hzU; exact ⟨_, hzU⟩
          have h3 : U ∈ (Refresh.complete w (36 + (s' - 36))).image (fun A => A.image (lateTipSite k t h ⟨s' - 36, by omega⟩)) := by
            by_contra hn; simp [h1, h2, hn] at hU
          obtain ⟨A', _, rfl⟩ := mem_image.mp h3; obtain ⟨u', _, rfl⟩ := mem_image.mp hzU
          unfold lateTipSite; split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨b, rfl⟩ := hpaid
      obtain ⟨s0, _, hs0⟩ := mem_image.mp hzS
      cases s0 <;> simp [Board.sink, Board.paid] at hs0
  · -- Unreachable arrival run: `nameMass = 0 ≤ RHS`!
    push_neg at harr_reach
    obtain ⟨u, hu⟩ := harr_reach
    have hzero : p.nameMass k q t r .normal (sweepWeights k t S δ r) (fun _ _ => none) x M = 0 := by
      unfold Tariff.nameMass
      refine sum_eq_zero fun v _ => sum_eq_zero fun l _ => sum_eq_zero fun ord hord => ?_
      unfold sweepWeights
      split_ifs with hcond
      · exfalso
        have hact := p.active_of_names k t r S .normal (fun _ _ => none) x v () ord hord
          (by intro l0; simp [InteriorFold.Bands.Boundary.centerSet] at hcond; rw [← hcond.1]; simp [InteriorFold.Bands.Boundary.centerSet])
          hcond.2.1 (fun z => ⟨fun _ h => by contradiction, rfl⟩)
        have hwit := p.run_witness k t r S .normal (fun _ => none) x ord ⟨0, by omega⟩ v hact (.inr (.inl u))
        have hsrc : (p.runPoint k t r .normal x (.inr (.inl u))).src =
            Donor.siteA w (p.runPoint k t r .normal x (.inr (.inl u))).start := rfl
        have hhit : ((paths45 k v (p.runLabel k t r S .normal (fun _ => none) x ord ⟨0, by omega⟩ (.inr (.inl u)))).site
            (p.runPoint k t r .normal x (.inr (.inl u))).start).val =
            Donor.siteA w (p.runPoint k t r .normal x (.inr (.inl u))).start := by
          rw [← hsrc]; exact hwit.1
        have hun := placed_unreachable w (paths45 k v (p.runLabel k t r S .normal (fun _ => none) x ord ⟨0, by omega⟩ (.inr (.inl u))))
          (Event.owner k r).isLt (v _).1.isLt
          (p.runPoint k t r .normal x (.inr (.inl u))).start 0
          (Donor.siteA w (p.runPoint k t r .normal x (.inr (.inl u))).start)
          (Donor.placed_A w _) (by simpa using hu)
        rw [Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hun
        exact hun hhit
      · rfl
    rw [hzero]
    have hnn : 0 ≤ (1 : ℚ) * ((∏ z, p.readPrice k 44 t .normal z (M z)) * p.shiftFactor k q t h) /
        p.totalPower k t r .normal x := by
      apply div_nonneg (mul_nonneg zero_le_one (mul_nonneg (prod_nonneg fun z _ => ?_) (by unfold Tariff.shiftFactor; positivity)))
        (p.power_pos k t r .normal x).le
      unfold Tariff.readPrice Rank.orderedPrice
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Slots.toll0 ..)
    exact hnn

/-! ## 6. Position-mass bound and unconditional `sweepCapAll_closed` -/

theorem sweep_positionMass_bound {q : ℕ} (k : Fin 3) (sp : SweepParams) (tr : TripleCertData)
    (hq46 : 46 ≤ q) (hk : tr.k = k.val) (hq : tr.q = q)
    (h : History) (y : ArrivalProfile) (hpeak : ∀ z : Fin 9, (sweepTimeline h y).adjust k z ≤ tr.e)
    (hsel : checkTripleSelection tr = true)
    (hdag : checkTripleTransferDAG tr sp = true)
    (S : Finset (Fin q)) (hS : S.card = h.1.val)
    (n : Fin 5) (δ : Fin n.val → UnionLaw.Shift) :
    UnionLaw.positionMass (Refresh.relSites k) 0 δ (sweepTrialMass k (sweepTimeline h y) S) ≤
      ((sp.guard : ℚ) / 2048) ^ n.val *
        ((((Event.width k - 1) ^ (q - h.1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ) *
          ∏ z : Fin 11, (sweepTariff sp).entry k 44 (sweepTimeline h y)
            (fun _ _ => false) z none none) := by
  let t := sweepTimeline h y
  let p := sweepTariff sp
  have hS_t : S.card = (t.state 0).1.val := by simpa [t, sweepTimeline_state_zero] using hS
  have hpass : ∀ M : Fin 11 → FirstCover.Miss, Tariff.passing 44 t M :=
    fun M z => sweepTimeline_pass h y z (M z)
  -- Rewrite `positionMass` as `avg_r (ticketMass / card Pool)`
  have hpos_eq : UnionLaw.positionMass (Refresh.relSites k) 0 δ (sweepTrialMass k t S) =
      avg (fun r : Ticket =>
        Tariff.ticketMass k q r (fun v M => ∑ _l : Unit, sweepWeights k t S δ r v M ()) /
          (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ)) := by
    unfold UnionLaw.positionMass avg Tariff.ticketMass sweepTrialMass sweepTapeWeight sweepWeights
    simp only [Fintype.sum_unique, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul]
    rw [sum_comm, ← sum_div]
    refine congrArg (· / _) (sum_congr rfl fun r _ => ?_)
    have hpool_pos : (0 : ℚ) < (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) := by
      letI : Nonempty (Pool (Option (Fin q)) Ranks) := ⟨fun _ z => ⟨0, (Paths.limits z.val).1⟩⟩
      exact_mod_cast Fintype.card_pos
    rw [sum_comm, ← sum_div]
    have hrew : ∀ v : Fin q → Donor.Tape45 (Event.width k),
        (∑ M : Fin 11 → FirstCover.Miss,
          (if InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
              Refresh.tapeCounts (bundle45 k v) (Event.path k r) t ∧
              sweepCovered45 (bundle45 k v) (Event.path k r) M then
            ((univ.filter fun g : Fin n.val → Fin q =>
              UnionLaw.positioned (Refresh.relSites k (r, v)) 0 g δ).card : ℚ) /
              (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ)
          else 0) *
          (∑ u : Pool (Option (Fin q)) Ranks with Refresh.tapeMask (bundle45 k v) (Event.path k r) u = M, (1 : ℚ))) /
          (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) =
        (∑ g : Fin n.val → Fin q,
          if UnionLaw.positioned (Refresh.relSites k (r, v)) 0 g δ then
            ∑ M : Fin 11 → FirstCover.Miss,
              if InteriorFold.Bands.Boundary.centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
                  Refresh.tapeCounts (bundle45 k v) (Event.path k r) t ∧
                  sweepCovered45 (bundle45 k v) (Event.path k r) M then
                Refresh.maskRate (bundle45 k v) (Event.path k r) M
              else 0
          else 0) / (Fintype.card (Fin q → Donor.Tape45 (Event.width k)) : ℚ) := by
      intro v
      rw [sum_div, sum_ite_eq, sum_const, nsmul_eq_mul]
      simp only [← sum_div, sum_mul, mul_div_assoc]
      rw [sum_div]
      refine sum_congr rfl fun M _ => ?_
      have hrate : (∑ u : Pool (Option (Fin q)) Ranks with Refresh.tapeMask (bundle45 k v) (Event.path k r) u = M, (1 : ℚ)) /
          (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) = Refresh.maskRate (bundle45 k v) (Event.path k r) M := by
        unfold Refresh.maskRate avg; rw [sum_filter]
      split_ifs with hcond
      · rw [← hrate]; ring
      · simp
    rw [sum_div]
    refine (sum_congr rfl fun v _ => (hrew v).symm).symm.trans ?_
    rw [← sum_div, sum_comm]
  rw [hpos_eq]
  -- Pointwise bound for every `r : Ticket` via `Census.records` + `Records.bound` + `shift_cost_sum`
  have hpt : ∀ r : Ticket,
      Tariff.ticketMass k q r (fun v M => ∑ _l : Unit, sweepWeights k t S δ r v M ()) /
        (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) ≤
      ((sp.guard : ℚ) / 2048) ^ n.val *
        ((((Event.width k - 1) ^ (q - h.1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ) *
          ∏ z : Fin 11, p.entry k 44 t (fun _ _ => false) z none none) := by
    intro r
    have hcen : p.Census k q 44 t n.val r .normal 1 (sweepWeights k t S δ r) (fun _ _ => none) := by
      refine ⟨sweepWeights_nonneg k t S δ r, fun v M _ hne => ?_, fun v M _ _ z => ?_,
        Tariff.allowance_of_names _ _ _ _ _ _ _ _ _ _ _
          (sweep_nameBudget k t S δ r sp tr hq46 hS_t hk hq hpeak hpass hsel hdag)⟩
      · unfold sweepWeights at hne; split_ifs at hne with hc; exact hc.2.1; exact (hne rfl).elim
      · exact ⟨fun _ h => by contradiction, rfl, p.tape_support k r v z⟩
    have hbd := hcen.records.bound zero_le_one
    have hgrp : hcen.records.grouped = fun v M => ∑ _l : Unit, sweepWeights k t S δ r v M () := by
      funext v M; exact hcen.grouped v M
    rw [hgrp, one_mul, p.shift_cost_sum k q 44 t n.val (Event.path k r) .normal (fun _ _ => false)] at hbd
    refine hbd.trans (le_of_eq ?_)
    unfold Tariff.shiftPrice FirstCover.Cases.product Tariff.shiftFactor
    simp only [p, t, sweepTariff_terminalRate, sweepTimeline_state_zero]
    ring
  calc avg (fun r : Ticket => Tariff.ticketMass k q r _ / (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ))
      ≤ avg (fun _ : Ticket => ((sp.guard : ℚ) / 2048) ^ n.val *
          ((((Event.width k - 1) ^ (q - h.1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ) *
            ∏ z : Fin 11, p.entry k 44 t (fun _ _ => false) z none none)) := avg_order hpt
    _ = _ := by
        unfold avg
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- Unconditional proof of `SweepCapAll` (`3.1.2`), closing Heavy `3.1` (`sweepRetained`)! -/
theorem sweepCapAll_closed : SweepCapAll := by
  intro k q hlo hhi e he h hacc
  have hq73 : q ≤ 73 := by fin_cases k <;> (have : edgeCut _ ≤ 74 := by decide +kernel; omega)
  have hend : MiddleBand.endpoints true false = {1, 2, 3, 5, 8, 13, 20, 29} := by decide +kernel
  have he_mem : e ∈ ({1, 2, 3, 5, 8, 13, 20, 29} : Finset ℕ) := by rwa [← hend]
  let j : Fin 8 := ⟨idx8 e, by
    simp only [mem_insert, mem_singleton] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have he_eq : endpoint8 j = e := by
    simp only [mem_insert, mem_singleton] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  set sp := (sweepRowParams k q).getD j.val ⟨[], [], 0⟩
  set tr := (sweepRowCerts k q).getD j.val ⟨0, 46, 4, 1, [], 0, [], []⟩
  have hcert := sweep_donor_certs_all k q hlo hhi j
  have hmeta := sweep_donor_meta k q hlo hhi j
  have hsp_eq : paramsOf (sweepRowParams k q) e = sp := rfl
  -- Apply `SweepMatrix.profile_cap`
  refine SweepMatrix.profile_cap k
    (fun b => sweepWords k b (sp.pAt b) (sp.rhoAt b))
    ((sweepSchedule k (paramsOf (sweepRowParams k q))).terminal e) h
    (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true false e a r)
    (fun _ _ ha => ha.2.1) ?_
  intro y hy
  by_cases hlast13 : (h.2 10).1.val < 13
  · have hpeak : ∀ z : Fin 9, (sweepTimeline h y).adjust k z ≤ tr.e := by
      intro z
      rw [hmeta.2.2, he_eq]
      have hstep := hy ⟨z.val, by omega⟩
      have hle := hacc.1 ⟨z.val, by omega⟩
      unfold FirstCover.Timeline.adjust FirstCover.Timeline.exits
      have h1 := (sweepTimeline_state_castSucc h y ⟨z.val, by omega⟩).1
      have h2 := (sweepTimeline_state_succ h y ⟨z.val, by omega⟩).1
      simp only [h1, h2, sweepTimeline]
      unfold SweepMatrix.validStep at hstep
      omega
    have hbd := sweep_profile_of_positions k e sp hlo hq73 h y hy hlast13
      (sweep_positionMass_bound k sp tr hlo hmeta.1 hmeta.2.1 h y hpeak hcert.1 hcert.2)
    simpa [sweepSchedule, hsp_eq, sweepWords] using hbd
  · -- When `¬ (h.2 10).1.val < 13`, the event is empty because `sweepAllowed` implies `(h.2 10).1.val < 13`!
    have hempty : ∀ (a : Bucket q) (r : Ticket),
        ¬ (((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧ encode k a r = h) ∧
          arrivalCode k a r = y) := by
      rintro a r ⟨⟨⟨_, hpk⟩, henc⟩, _⟩
      have h13 : (h.2 10).1.val < 13 := by
        have hlt := (encode_exact k a r hpk.1).2.1 10
        rw [henc] at hlt
        have hall := hpk.1
        unfold MiddleBand.sweepAllowed at hall
        push_neg at hall
        have hc := hall.2.2.1 ⟨9, by decide⟩
        have heq_hit : (hits ((MiddleBand.physical k q).center r ⟨9, by decide⟩) a).card = (h.2 10).1.val := by
          rw [← hlt]; rfl
        omega
      exact hlast13 h13
    have hz : prob q (fun a r =>
        ((Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧ encode k a r = h) ∧
          arrivalCode k a r = y) = 0 := by
      simp [prob, avg, Masks.ind, hempty]
    rw [hz]
    simp only [sweepSchedule, hsp_eq, if_neg hlast13, zero_mul, mul_zero, le_rfl]

end
#print axioms sweep_donor_meta
#print axioms rawSlot_ne_arrivalSite
#print axioms rawSlot_ne_guard
#print axioms rawSlot_pair_inj
#print axioms sweep_row_count
#print axioms sweep_covered_of_45
#print axioms sweep_nameBudget
#print axioms sweep_positionMass_bound
#print axioms sweepCapAll_closed
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonor
