import Uniform2752FinalPProductRouteV2
import Uniform2752QuietAssemble
import Uniform2752QuietReplace

/-!
Statement and proofs; built by the lead before landing.

Statement first. Depth-four prefix comparison on quiet helpers (section 1 of the Product
late-pair analysis):
* `coreTl`, `coreTl_injective`, `image_coreTl_univ`, and `corePrefix4_eq_iff_div`:
  exact bijection `Reentry.Core k ≃ range (Event.width k * 2 ^ 44)` via 44-step unreduced
  locations, with `corePrefix4 k x = p₄ ↔ coreTl k x / 2 ^ 40 = prefix4Tl k p₄`;
* `fullQuietSet`, `pinnedQuietSet`, `fullQuietSet_lower_bounds`, and
  `pinnedQuietSet_upper_bounds`:
  exact `cntSil` / `cntPin` characterizations, lower bounds `|Q| ≥ quietTotalLo k` and
  `|Q(v)| ≥ quietSideLo k` (`v ∈ regions c`), and relaxed `[16, 44)` upper bounds
  `|Q_p| ≤ 1077882375427` and `|Q_p(v)| ≤ 530329055`;
* `pairEtaOf`, `pinnedQuietSet_card_le`, `pinnedQuietSet_side_le`, `fullQuietSet_quietHistory`,
  and `pinnedQuiet_sum_le`:
  `|Q_p| ≤ η |Q|`, `|Q_p(v)| ≤ η |Q(v)|` for `v ∈ regions c`, `QuietHistory k z 11 (fullQuietSet k z)`,
  and `∑ x ∈ Q_p, F ((routeOf k x).site 44) ≤ η * ∑ x ∈ Q, F ((routeOf k x).site 44)` for every
  off-center flat monotone site test `F : Site → ℚ` and every `p₄ : Reentry.Prefix4 k`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-! ### Computable Integer Bounds and Width Certificates (No Classical Choice) -/

/-- Upper bound `2^i - L(2^(a+i)) - L(2^i)` on per-source silent count at step `a + i`. -/
def quietStepCap (a i : ℕ) : ℕ :=
  2 ^ i - 2 ^ (a + i) / 2049 - 2 ^ i / 2049

/-- Section 1 lower bound `A(u)` on `|fullQuietSet k z|`. -/
def quietTotalLo (k : Fin 3) : ℕ :=
  let u := Event.width k
  let a := 7 - k.val
  let n := 44 - a
  (u - 1) * 2 ^ 44 -
    ((List.range n).map fun i => quietStepCap a i * (3 * 2 ^ (n - 1 - i))).sum

/-- Section 1 lower bound `B(u)` on `|fullQuietSet k z ∩ {site 44 = v}|` for `v ∈ regions c`. -/
def quietSideLo (k : Fin 3) : ℕ :=
  let a := 7 - k.val
  let n := 44 - a
  2 ^ n -
    (Reentry.ceiling (2 ^ 44) + Reentry.ceiling (2 ^ n) +
      ((List.range n).map fun i =>
        if 3 * 2 ^ (n - 1 - i) ≤ 512 then 0
        else quietStepCap a i * Reentry.ceiling (3 * 2 ^ (n - 1 - i))).sum)

/-- Lower bound `J_{16+m}` on alternate-parent mass in the relaxed `[16, 44)` test. -/
def pinFloor (m : ℕ) : ℕ :=
  2 ^ (12 + m) / 2049 -
    ((List.range m).map fun j =>
      if 3 * 2 ^ (m - 1 - j) ≤ 1024 then 0
      else Reentry.ceiling (2 ^ (12 + j)) * Reentry.ceiling (3 * 2 ^ (m - 1 - j))).sum

/-- Section 1 total upper bound `1077882375427` on `|pinnedQuietSet k z p₄|`. -/
def pinTotalHi : ℕ :=
  2 ^ 40 - ((List.range 28).map fun i => pinFloor i * (3 * 2 ^ (27 - i))).sum

/-- Section 1 per-site upper bound `530329055` on `|pinnedQuietSet k z p₄ ∩ {site 44 = v}|`. -/
def pinSideHi : ℕ :=
  Reentry.ceiling (2 ^ 40) -
    ((List.range 28).map fun i => pinFloor i * ((3 * 2 ^ (27 - i)) / 2049)).sum

private theorem quietTotalLo_pos (k : Fin 3) : 0 < quietTotalLo k := by
  revert k
  decide +kernel

private theorem pin_ratio_cert (k : Fin 3) :
    39 * ((Event.width k - 1) * 2 ^ 44) * pinTotalHi ≤ 40 * 2 ^ 40 * quietTotalLo k ∧
      39 * ((Event.width k - 1) * 2 ^ 44) * pinSideHi ≤ 40 * 2 ^ 40 * quietSideLo k := by
  revert k
  decide +kernel

private theorem width_sub_one_pos (k : Fin 3) : 0 < Event.width k - 1 := by
  revert k
  decide +kernel

open scoped Classical BigOperators
noncomputable section

private theorem mem_filter_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} {x : α} :
    x ∈ @Finset.filter α P instDec s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P instDec s x

private theorem filter_eq_empty_iff' {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    @Finset.filter α P instDec s = ∅ ↔ ∀ x ∈ s, ¬ P x :=
  @Finset.filter_eq_empty_iff α P instDec s

private theorem card_filter_eq_sum_ite {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    (@Finset.filter α P instDec s).card = ∑ x ∈ s, @ite _ (P x) (instDec x) 1 0 :=
  @Finset.card_filter α P instDec s

private theorem list_range_sum_eq (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-! ### Section 1: Exact Bijection `coreTl` on `Reentry.Core k` -/

/-- Unreduced 44-step location of `x : Reentry.Core k` in `0 .. Event.width k * 2 ^ 44 - 1`. -/
def coreTl (k : Fin 3) (x : Reentry.Core k) : ℕ :=
  Reentry.tl ((Reentry.routeOf k x).site 0).val (Reentry.routeOf k x).dir 44

theorem coreTl_lt (k : Fin 3) (x : Reentry.Core k) :
    coreTl k x < Event.width k * 2 ^ 44 := by
  unfold coreTl
  obtain ⟨e, he, hT⟩ :=
    Reentry.tl_split ((Reentry.routeOf k x).site 0).val (Reentry.routeOf k x).dir 44
  have hs0 : ((Reentry.routeOf k x).site 0).val = x.1.val := (Reentry.canonical k).1 x
  have hlt : x.1.val + 1 ≤ Event.width k := x.1.isLt
  have hmul : (x.1.val + 1) * 2 ^ 44 ≤ Event.width k * 2 ^ 44 :=
    Nat.mul_le_mul_right (2 ^ 44) hlt
  have hdist : (x.1.val + 1) * 2 ^ 44 = x.1.val * 2 ^ 44 + 2 ^ 44 := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hT, hs0]
  omega

theorem coreTl_injective (k : Fin 3) : Function.Injective (coreTl k) := by
  intro x y hxy
  have hA := Reentry.canonical k
  obtain ⟨h0, hdir⟩ := Reentry.tl_inj _ _ _ _ 44 hxy
  rw [hA.1 x, hA.1 y] at h0
  exact hA.2 x y (Fin.ext h0) hdir

theorem image_coreTl_univ (k : Fin 3) :
    (Finset.univ : Finset (Reentry.Core k)).image (coreTl k) =
      Finset.range (Event.width k * 2 ^ 44) := by
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (coreTl_lt k x)
  · rw [Finset.card_range, Finset.card_image_of_injective _ (coreTl_injective k),
      Finset.card_univ, Reentry.coreSize k]

theorem tl_add_div (x0 : ℕ) (dir : ℕ → Bool) (t : ℕ) :
    ∀ m : ℕ, Reentry.tl x0 dir (t + m) / 2 ^ m = Reentry.tl x0 dir t
  | 0 => by simp
  | m + 1 => by
      have hb : (dir (t + m)).toNat ≤ 1 := Reentry.toNat_le (dir (t + m))
      have hstep : Reentry.tl x0 dir (t + (m + 1)) =
          2 * Reentry.tl x0 dir (t + m) + (dir (t + m)).toNat := by
        rw [← Nat.add_assoc]; rfl
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have hdiv2 : (2 * Reentry.tl x0 dir (t + m) + (dir (t + m)).toNat) / 2 =
          Reentry.tl x0 dir (t + m) := by omega
      rw [hstep, hpow, ← Nat.div_div_eq_div_mul, hdiv2, tl_add_div x0 dir t m]

/-- Unreduced 4-step prefix index `p₄.1 * 16 + bits` in `0 .. Event.width k * 16 - 1`. -/
def prefix4Tl (k : Fin 3) (p₄ : Reentry.Prefix4 k) : ℕ :=
  Reentry.tl p₄.1.val (fun i => if h : i < 4 then p₄.2 ⟨i, h⟩ else false) 4

theorem prefix4Tl_lt (k : Fin 3) (p₄ : Reentry.Prefix4 k) :
    prefix4Tl k p₄ < Event.width k * 2 ^ 4 := by
  unfold prefix4Tl
  obtain ⟨e, he, hT⟩ :=
    Reentry.tl_split p₄.1.val (fun i => if h : i < 4 then p₄.2 ⟨i, h⟩ else false) 4
  have hmul : (p₄.1.val + 1) * 2 ^ 4 ≤ Event.width k * 2 ^ 4 :=
    Nat.mul_le_mul_right (2 ^ 4) p₄.1.isLt
  have hdist : (p₄.1.val + 1) * 2 ^ 4 = p₄.1.val * 2 ^ 4 + 2 ^ 4 := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hT]
  omega

private theorem tl_congr_lt (x0 : ℕ) (c d : ℕ → Bool) :
    ∀ (t : ℕ), (∀ s < t, c s = d s) → Reentry.tl x0 c t = Reentry.tl x0 d t
  | 0, _ => rfl
  | t + 1, h => by
      have ih := tl_congr_lt x0 c d t (fun s hs => h s (Nat.lt_succ_of_lt hs))
      have ht := h t (Nat.lt_succ_self t)
      show 2 * Reentry.tl x0 c t + (c t).toNat = 2 * Reentry.tl x0 d t + (d t).toNat
      rw [ih, ht]

theorem corePrefix4_eq_iff_div (k : Fin 3) (x : Reentry.Core k) (p₄ : Reentry.Prefix4 k) :
    corePrefix4 k x = p₄ ↔ coreTl k x / 2 ^ 40 = prefix4Tl k p₄ := by
  have hdiv : coreTl k x / 2 ^ 40 =
      Reentry.tl ((Reentry.routeOf k x).site 0).val (Reentry.routeOf k x).dir 4 := by
    unfold coreTl
    exact tl_add_div ((Reentry.routeOf k x).site 0).val (Reentry.routeOf k x).dir 4 40
  have hs0 : ((Reentry.routeOf k x).site 0).val = x.1.val := (Reentry.canonical k).1 x
  have hdir4 : ∀ i : ℕ, (hi : i < 4) →
      (Reentry.routeOf k x).dir i = x.2 ⟨i, lt_trans hi (by norm_num)⟩ := by
    intro i hi
    unfold Reentry.routeOf
    try dsimp only
    rw [dif_pos (lt_trans hi (by norm_num))]
  rw [hdiv, hs0]
  unfold prefix4Tl
  constructor
  · rintro rfl
    refine tl_congr_lt x.1.val _ _ 4 (fun i hi => ?_)
    rw [dif_pos hi, hdir4 i hi]
    rfl
  · intro heq
    obtain ⟨h1, hd⟩ := Reentry.tl_inj _ _ _ _ 4 heq
    apply Prod.ext
    · exact Fin.ext h1
    · funext i
      have hi := hd i.val i.isLt
      rw [dif_pos i.isLt, hdir4 i.val i.isLt] at hi
      exact hi

/-! ### Section 2: `fullQuietSet` and `pinnedQuietSet` via `cntSil` and `cntPin` -/

/-- All off-root cores in `Reentry.Core k` that remain `.dark` through all 11 blocks against `z`. -/
def fullQuietSet (k : Fin 3) (z : Reentry.Core k) : Finset (Reentry.Core k) :=
  Finset.univ.filter fun x =>
    x.1 ≠ z.1 ∧
      ∀ b < 11,
        Reentry.Models (Reentry.routeOf k x) (Contacts.fromRoute (Reentry.coreWord k z))
          (4 * b) .dark

/-- Subset of `fullQuietSet k z` having fixed depth-4 prefix `p₄`. -/
def pinnedQuietSet (k : Fin 3) (z : Reentry.Core k) (p₄ : Reentry.Prefix4 k) :
    Finset (Reentry.Core k) :=
  (fullQuietSet k z).filter fun x => corePrefix4 k x = p₄

theorem mem_fullQuietSet (k : Fin 3) (z x : Reentry.Core k) :
    x ∈ fullQuietSet k z ↔
      x.1 ≠ z.1 ∧
        ∀ b < 11,
          Reentry.Models (Reentry.routeOf k x) (Contacts.fromRoute (Reentry.coreWord k z))
            (4 * b) .dark := by
  unfold fullQuietSet
  exact mem_filter_iff.trans (and_iff_right (Finset.mem_univ x))

theorem mem_pinnedQuietSet (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k) (x : Reentry.Core k) :
    x ∈ pinnedQuietSet k z p₄ ↔
      x ∈ fullQuietSet k z ∧ corePrefix4 k x = p₄ := by
  unfold pinnedQuietSet
  exact mem_filter_iff

theorem models_dark_all_iff_silent (a w : Contacts.Path) :
    (∀ b < 11, Reentry.Models a w (4 * b) .dark) ↔
      (∀ s < 44, Reentry.event a w s = .silent) := by
  constructor
  · intro hm s hs
    have hb : s / 4 < 11 := by omega
    have hn : s % 4 < 4 := Nat.mod_lt s (by norm_num)
    have hslot := (hm (s / 4) hb).2 (s % 4) hn
    unfold Reentry.slot Reentry.Run.atSlot at hslot
    have he : 4 * (s / 4) + s % 4 = s := by omega
    rwa [he] at hslot
  · intro hsil b hb
    refine ⟨trivial, fun n hn => ?_⟩
    unfold Reentry.slot Reentry.Run.atSlot
    exact hsil (4 * b + n) (by omega)

theorem mem_fullQuietSet_iff_sil (k : Fin 3) (z x : Reentry.Core k) :
    x ∈ fullQuietSet k z ↔
      Reentry.Sil z.1.val (Contacts.fromRoute (Reentry.coreWord k z)).dir 44 (coreTl k x) := by
  have hA := Reentry.canonical k
  have hx0 : ((Reentry.routeOf k x).site 0).val = x.1.val := hA.1 x
  have hz0 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  have hsil := Reentry.sil_tl (Reentry.routeOf k x) (Contacts.fromRoute (Reentry.coreWord k z)) 44
  rw [hx0, hz0] at hsil
  unfold coreTl
  rw [mem_fullQuietSet, models_dark_all_iff_silent, hx0, hsil]
  exact and_congr ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩ Iff.rfl

theorem fullQuietSet_off_center_44 (k : Fin 3) (z : Reentry.Core k)
    {x : Reentry.Core k} (hx : x ∈ fullQuietSet k z) :
    (Reentry.routeOf k x).site 44 ≠
      (Contacts.fromRoute (Reentry.coreWord k z)).site 44 := by
  let a := Reentry.routeOf k x
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  have hsil := (models_dark_all_iff_silent a w).mp ((mem_fullQuietSet k z x).mp hx).2 43 (by norm_num)
  have hslot3 : Reentry.slot a w 40 3 = .silent := hsil
  have hcarry := Reentry.carry a w 40 3
  rw [hslot3] at hcarry
  have hcen4 : (Reentry.slot a w 40 4).central = false := hcarry.symm
  intro heq
  have htrue : (Reentry.slot a w 40 4).central = true :=
    (Reentry.sameCenter a w 40 4).mpr heq
  rw [hcen4] at htrue
  exact Bool.false_ne_true htrue

theorem sdiff_inj_left {s v c : Site} :
    Reentry.sdiff s c = Reentry.sdiff v c ↔ s = v := by
  constructor
  · intro h
    have hs := s.isLt
    have hv := v.isLt
    have hc := c.isLt
    unfold Reentry.sdiff at h
    have h1 : (s.val + 2049 - c.val) % 2049 =
        if c.val ≤ s.val then s.val - c.val else s.val + 2049 - c.val := by
      split_ifs <;> omega
    have h2 : (v.val + 2049 - c.val) % 2049 =
        if c.val ≤ v.val then v.val - c.val else v.val + 2049 - c.val := by
      split_ifs <;> omega
    rw [h1, h2] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · rintro rfl; rfl

theorem sdiff_add_right (c d : Site) : Reentry.sdiff (c + d) c = d.val := by
  have hc := c.isLt
  have hd := d.isLt
  unfold Reentry.sdiff
  rw [Fin.val_add]
  have hm : (c.val + d.val) % 2049 =
      if c.val + d.val < 2049 then c.val + d.val else c.val + d.val - 2049 := by
    split_ifs <;> omega
  rw [hm]
  split_ifs <;> omega

theorem sdiff_mem_regions {c v : Site} (hv : v ∈ PhysicalRanks.regions c) :
    512 ≤ Reentry.sdiff v c ∧ Reentry.sdiff v c ≤ 1537 ∧ Reentry.sdiff v c < 2049 := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
  rw [sdiff_add_right]
  simp only [PhysicalRanks.shifts, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem image_filter_coreTl (k : Fin 3) (P : ℕ → Prop)
    {inst1 : DecidablePred (fun x : Reentry.Core k => P (coreTl k x))}
    [inst2 : DecidablePred P] :
    (@Finset.filter (Reentry.Core k) (fun x => P (coreTl k x)) inst1 Finset.univ).image
      (coreTl k) =
    @Finset.filter ℕ P inst2
      ((Finset.univ : Finset (Reentry.Core k)).image (coreTl k)) := by
  ext n
  simp only [Finset.mem_image, mem_filter_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hP, rfl⟩; exact ⟨⟨x, rfl⟩, hP⟩
  · rintro ⟨⟨x, rfl⟩, hP⟩; exact ⟨x, hP, rfl⟩

theorem countSite_fullQuietSet_eq (k : Fin 3) (z : Reentry.Core k) (v : Site) :
    let w := Contacts.fromRoute (Reentry.coreWord k z)
    Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v =
      Reentry.cntSil z.1.val w.dir (Event.width k) 44 (Reentry.sdiff v (w.site 44)) := by
  intro w
  have hz0 : (w.site 0).val = z.1.val := (Reentry.canonical k).1 z
  let P (n : ℕ) : Prop :=
    Reentry.Sil z.1.val w.dir 44 n ∧
      Reentry.dif n (Reentry.tl z.1.val w.dir 44) = Reentry.sdiff v (w.site 44)
  have hfilter :
      (fullQuietSet k z).filter (fun x => (Reentry.routeOf k x).site 44 = v) =
        Finset.univ.filter (fun x : Reentry.Core k => P (coreTl k x)) := by
    ext x
    rw [mem_filter_iff, mem_filter_iff, and_iff_right (Finset.mem_univ x),
      mem_fullQuietSet_iff_sil]
    dsimp only [P]
    refine and_congr_right fun _ => ?_
    rw [← sdiff_inj_left (c := w.site 44), Reentry.sdiff_dif, hz0]
    rfl
  unfold Reentry.countSite
  rw [hfilter, ← Finset.card_image_of_injective _ (coreTl_injective k),
    image_filter_coreTl k P, image_coreTl_univ]
  unfold Reentry.cntSil
  rw [card_filter_eq_sum_ite]

theorem card_fullQuietSet_eq (k : Fin 3) (z : Reentry.Core k) :
    let w := Contacts.fromRoute (Reentry.coreWord k z)
    (fullQuietSet k z).card =
      Reentry.vtotal (Reentry.cntSil z.1.val w.dir (Event.width k) 44) := by
  intro w
  let P (n : ℕ) : Prop := Reentry.Sil z.1.val w.dir 44 n
  have hfilter : fullQuietSet k z =
      Finset.univ.filter (fun x : Reentry.Core k => P (coreTl k x)) := by
    ext x
    rw [mem_fullQuietSet_iff_sil, mem_filter_iff, and_iff_right (Finset.mem_univ x)]
  rw [hfilter, ← Finset.card_image_of_injective _ (coreTl_injective k),
    image_filter_coreTl k P, image_coreTl_univ]
  unfold Reentry.vtotal
  refine (?_ : ((Finset.range (Event.width k * 2 ^ 44)).filter P).card =
      ((Finset.range (Event.width k * 2 ^ 44)).filter
        (fun n => Reentry.Sil z.1.val w.dir 44 n)).card).trans
    (Reentry.count_sil z.1.val w.dir (Event.width k) 44).symm
  congr 1

/-- Silent prefixes of length `t ≥ 4` extending the fixed 4-step prefix `s4`. -/
noncomputable def cntPin (z0 s4 : ℕ) (c : ℕ → Bool) (t r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ (t - 4)),
    if Reentry.Sil z0 c t (s4 * 2 ^ (t - 4) + i) ∧
        Reentry.dif (s4 * 2 ^ (t - 4) + i) (Reentry.tl z0 c t) = r
    then 1 else 0

theorem countSite_pinnedQuietSet_eq (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k) (v : Site) :
    let w := Contacts.fromRoute (Reentry.coreWord k z)
    Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v =
      cntPin z.1.val (prefix4Tl k p₄) w.dir 44 (Reentry.sdiff v (w.site 44)) := by
  intro w
  have hz0 : (w.site 0).val = z.1.val := (Reentry.canonical k).1 z
  let s4 := prefix4Tl k p₄
  have hs4 : s4 < Event.width k * 2 ^ 4 := prefix4Tl_lt k p₄
  let Q (n : ℕ) : Prop :=
    (Reentry.Sil z.1.val w.dir 44 n ∧ n / 2 ^ 40 = s4) ∧
      Reentry.dif n (Reentry.tl z.1.val w.dir 44) = Reentry.sdiff v (w.site 44)
  have hfilter :
      (pinnedQuietSet k z p₄).filter (fun x => (Reentry.routeOf k x).site 44 = v) =
        Finset.univ.filter (fun x : Reentry.Core k => Q (coreTl k x)) := by
    ext x
    rw [mem_filter_iff, mem_pinnedQuietSet, mem_filter_iff,
      and_iff_right (Finset.mem_univ x), mem_fullQuietSet_iff_sil, corePrefix4_eq_iff_div]
    dsimp only [Q, s4]
    refine and_congr_right fun _ => ?_
    rw [← sdiff_inj_left (c := w.site 44), Reentry.sdiff_dif, hz0]
    rfl
  unfold Reentry.countSite
  rw [hfilter, ← Finset.card_image_of_injective _ (coreTl_injective k),
    image_filter_coreTl k Q, image_coreTl_univ]
  unfold cntPin
  have h40 : 44 - 4 = 40 := rfl
  let R (i : ℕ) : Prop :=
    Reentry.Sil z.1.val w.dir 44 (s4 * 2 ^ 40 + i) ∧
      Reentry.dif (s4 * 2 ^ 40 + i) (Reentry.tl z.1.val w.dir 44) = Reentry.sdiff v (w.site 44)
  have hrhs :
      (∑ i ∈ Finset.range (2 ^ (44 - 4)),
        if Reentry.Sil z.1.val w.dir 44 (s4 * 2 ^ (44 - 4) + i) ∧
            Reentry.dif (s4 * 2 ^ (44 - 4) + i) (Reentry.tl z.1.val w.dir 44) =
              Reentry.sdiff v (w.site 44)
        then 1 else 0) =
      ((Finset.range (2 ^ 40)).filter R).card := by
    rw [h40, card_filter_eq_sum_ite]
  rw [hrhs]
  refine Finset.card_bij (fun n _ => n - s4 * 2 ^ 40) ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, ⟨⟨hsil, hdiv⟩, hdif⟩⟩ := mem_filter_iff.mp hn
    obtain ⟨hlo, hhi⟩ := (Reentry.div_eq_iff' n (2 ^ 40) s4 (by positivity)).mp hdiv
    have hadd : s4 * 2 ^ 40 + (n - s4 * 2 ^ 40) = n := by omega
    refine mem_filter_iff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [R]
    rw [hadd]
    exact ⟨hsil, hdif⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨_, ⟨⟨_, hdiv₁⟩, _⟩⟩ := mem_filter_iff.mp hn₁
    obtain ⟨_, ⟨⟨_, hdiv₂⟩, _⟩⟩ := mem_filter_iff.mp hn₂
    obtain ⟨hlo₁, _⟩ := (Reentry.div_eq_iff' n₁ (2 ^ 40) s4 (by positivity)).mp hdiv₁
    obtain ⟨hlo₂, _⟩ := (Reentry.div_eq_iff' n₂ (2 ^ 40) s4 (by positivity)).mp hdiv₂
    omega
  · intro i hi
    obtain ⟨hir, hsil, hdif⟩ := mem_filter_iff.mp hi
    have hi_lt : i < 2 ^ 40 := Finset.mem_range.mp hir
    refine ⟨s4 * 2 ^ 40 + i, ?_, by omega⟩
    have hn_lt : s4 * 2 ^ 40 + i < Event.width k * 2 ^ 44 := by
      have hmul : (s4 + 1) * 2 ^ 40 ≤ (Event.width k * 2 ^ 4) * 2 ^ 40 :=
        Nat.mul_le_mul_right (2 ^ 40) hs4
      have hdist : (s4 + 1) * 2 ^ 40 = s4 * 2 ^ 40 + 2 ^ 40 := by
        rw [Nat.add_mul, Nat.one_mul]
      have hpow : Event.width k * 2 ^ 4 * 2 ^ 40 = Event.width k * 2 ^ 44 := by ring
      omega
    have hdiv : (s4 * 2 ^ 40 + i) / 2 ^ 40 = s4 :=
      (Reentry.div_eq_iff' _ (2 ^ 40) s4 (by positivity)).mpr
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi_lt _⟩
    exact mem_filter_iff.mpr ⟨Finset.mem_range.mpr hn_lt, ⟨hsil, hdiv⟩, hdif⟩

theorem card_pinnedQuietSet_eq (k : Fin 3) (z : Reentry.Core k) (p₄ : Reentry.Prefix4 k) :
    let w := Contacts.fromRoute (Reentry.coreWord k z)
    (pinnedQuietSet k z p₄).card =
      Reentry.vtotal (cntPin z.1.val (prefix4Tl k p₄) w.dir 44) := by
  intro w
  let c := w.site 44
  have hpart : (pinnedQuietSet k z p₄).card =
      ∑ v : Site, Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v := by
    unfold Reentry.countSite
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  simp_rw [countSite_pinnedQuietSet_eq k z p₄]
  unfold Reentry.vtotal
  refine Finset.sum_nbij' (fun v : Site => Reentry.sdiff v c)
    (fun r : ℕ => c + ⟨r % 2049, Nat.mod_lt r (by norm_num)⟩) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  · intro _ _; exact Finset.mem_univ _
  · intro v _
    apply sdiff_inj_left (c := c).mp
    rw [sdiff_add_right]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  · intro r hr
    have hr_lt : r < 2049 := Finset.mem_range.mp hr
    rw [sdiff_add_right]
    exact Nat.mod_eq_of_lt hr_lt
  · intro _ _; rfl

attribute [local irreducible] fullQuietSet pinnedQuietSet

/-! ### Section 3: Lower Bounds on `fullQuietSet` (`quietTotalLo` and `quietSideLo`) -/

private theorem cnt_eq_zero_512 (b L k' S r : ℕ)
    (h1 : 2049 * k' + 1 ≤ b + S) (h2 : b + L ≤ 2049 * k' + S)
    (hS : S ≤ 512) (hr1 : 512 ≤ r) (hr2 : r ≤ 1537) :
    Reentry.cnt b L r = 0 := by
  unfold Reentry.cnt
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [Reentry.mem_band] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  omega

private theorem Ui_cnt_zero_at_512 (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1)
    (b L k' R : ℕ) (hb : 1 ≤ b)
    (h1 : 2049 * k' ≤ b + R) (h2 : b + L ≤ 2049 * k' + R + 1)
    (hbig : (R + 1) * 2 ^ cs.length ≤ 512) (r : ℕ) (hr1 : 512 ≤ r) (hr2 : r ≤ 1537) :
    Reentry.Ui cs (Reentry.cnt b L) r = 0 := by
  obtain ⟨b', k'', _, e, g1, g2⟩ := Reentry.Ui_cnt_near cs hcs b L k' R hb h1 h2
  rw [e r (by omega)]
  exact cnt_eq_zero_512 b' _ k'' _ r g1 g2 hbig hr1 hr2

private theorem vtotal_Ui (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) :
    ∀ p : ℕ → ℕ, Reentry.vtotal (Reentry.Ui cs p) = 2 ^ cs.length * Reentry.vtotal p := by
  induction cs with
  | nil =>
      intro p
      simp [Reentry.Ui]
  | cons c cs ih =>
      intro p
      have hc : c ≤ 1 := hcs c (List.mem_cons_self ..)
      have hrest : ∀ x ∈ cs, x ≤ 1 := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
      simp only [Reentry.Ui, List.length_cons]
      rw [ih hrest (Reentry.U c p), Reentry.vtotal_U c hc p]
      ring

private theorem vtotal_eq_of_agree {p q : ℕ → ℕ} (h : Reentry.Agree p q) :
    Reentry.vtotal p = Reentry.vtotal q :=
  Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.mp hr)

private theorem vtotal_le_of_Le {p q : ℕ → ℕ} (h : Reentry.Le p q) :
    Reentry.vtotal p ≤ Reentry.vtotal q :=
  Finset.sum_le_sum fun r hr => h r (Finset.mem_range.mp hr)

private theorem sub_tot_helper {D V A B C S : ℕ} (h1 : D + V = A) (h2 : D ≤ B + S)
    (h3 : A = C + B) : C - S ≤ V := by omega

private theorem sub_side_helper {D N P X : ℕ} (h1 : D = P - N) (h2 : N ≤ P) (h3 : D ≤ X) :
    P - X ≤ N := by omega

/-- Section 1 lower bounds in plain variables (`z0 = z.1`, `c = w.dir`, `u = Event.width k`,
`a = 7 - k`, `n = 44 - a`). -/
private theorem quiet_lower_core (z0 : ℕ) (c : ℕ → Bool) (u a n : ℕ)
    (hz_lt : z0 < u) (hu : u * 2 ^ a = 2048) (han : a + n = 44) :
    (u - 1) * 2 ^ 44 - ∑ i ∈ Finset.range n, quietStepCap a i * (3 * 2 ^ (n - 1 - i)) ≤
        Reentry.vtotal (Reentry.cntSil z0 c u 44) ∧
      ∀ r, 512 ≤ r → r ≤ 1537 → r < 2049 →
        2 ^ n - (Reentry.ceiling (2 ^ 44) + Reentry.ceiling (2 ^ n) +
          ∑ i ∈ Finset.range n,
            if 3 * 2 ^ (n - 1 - i) ≤ 512 then 0
            else quietStepCap a i * Reentry.ceiling (3 * 2 ^ (n - 1 - i))) ≤
          Reentry.cntSil z0 c u 44 r := by
  obtain ⟨e, he, hT⟩ := Reentry.tl_split z0 c a
  have hP : (z0 + 1) * 2 ^ a ≤ 2048 := by
    rw [← hu]
    exact Nat.mul_le_mul_right _ hz_lt
  have hP2 : (z0 + 1) * 2 ^ a = z0 * 2 ^ a + 2 ^ a := by
    rw [Nat.add_mul, Nat.one_mul]
  have hcw : Reentry.tl z0 c a - z0 * 2 ^ a = e := by
    rw [hT]; exact Nat.add_sub_cancel_left _ _
  let N0 := Reentry.cntSil z0 c u a
  let cs : ℕ → Bool := fun i => c (a + i)
  let bits : ℕ → ℕ := fun i => (cs i).toNat
  have hbits : ∀ i, bits i ≤ 1 := fun i => Reentry.toNat_le (cs i)
  let N := Reentry.Ndp cs N0
  let E : ℕ → ℕ → ℕ := fun i => Reentry.exSum (cs i) (N i)
  let D0 : ℕ → ℕ := fun r => 2 ^ 0 - N0 r
  let b0 := 2049 - e
  let b1 := 2048 - (z0 * 2 ^ a + e)
  have hb0 : 1 ≤ b0 := by omega
  have hb1 : 1 ≤ b1 := by omega
  have hst : ∀ r < 2049, N0 r = Reentry.startN0 (z0 * 2 ^ a) (2 ^ a) e r := by
    intro r hr
    have h1 := Reentry.cntSil_start z0 c u a r hz_lt hu hr
    rwa [hcw] at h1
  have hz0 : N0 0 = 0 := by
    rw [hst 0 (by norm_num)]
    exact Reentry.start_zero _ _ _ he (by omega)
  have h1 : ∀ r < 2049, N0 r ≤ 1 := by
    intro r hr
    rw [hst r hr]
    exact Reentry.start_le _ _ _ _
  have h0_eq : ∀ r < 2049, D0 r = Reentry.cnt b0 (2 ^ a) r + Reentry.cnt b1 1 r := by
    intro r hr
    show 2 ^ 0 - N0 r = _
    rw [Nat.pow_zero, hst r hr]
    exact Reentry.start_cnt _ _ _ _ (by omega) he (by omega) hr
  have hN_le : ∀ m r, r < 2049 → N m r ≤ 2 ^ m :=
    DarkSurvival44.Ndp_le cs N0 hz0 h1
  have hrec : ∀ m r, r < 2049 → N (m + 1) r + E m r = Reentry.U (bits m) (N m) r :=
    fun m r hr => Reentry.Ndp_rec cs N0 hz0 m r hr
  have hDsol : ∀ m r, r < 2049 → Reentry.Dsol bits E D0 m r = 2 ^ m - N m r :=
    Reentry.Dsol_eq bits E N hN_le hrec
  have h44 : ∀ r, Reentry.cntSil z0 c u 44 r = N n r := by
    intro r
    dsimp only [N, N0, cs]
    rw [← Reentry.cntSil_ndp z0 c u a n r, han]
  have hN_cap : ∀ i r, r < 2049 → N i r ≤ quietStepCap a i := by
    intro i r hr
    have h0lo : Reentry.Le (Reentry.vadd (Reentry.cnt b0 (2 ^ a)) (Reentry.cnt b1 1)) D0 := by
      intro r' hr'; rw [h0_eq r' hr']; exact le_rfl
    have hlow := Reentry.Dsol_two_lower_lt bits hbits E D0 b0 (2 ^ a) b1 1 hb0 hb1 h0lo
      i (fun _ => 0) (fun j => DarkSurvival44.bbOf (cs j))
      (fun j _ => by unfold DarkSurvival44.bbOf; split_ifs <;> omega)
      (fun _ _ _ _ => by simp [Reentry.vsmul]) r hr
    simp only [Nat.zero_mul, Finset.sum_const_zero, Nat.add_zero, Nat.mul_one] at hlow
    rw [hDsol i r hr, show 2 ^ i * 2 ^ a = 2 ^ (a + i) by rw [← Nat.pow_add, Nat.add_comm]] at hlow
    have hNi := hN_le i r hr
    unfold quietStepCap
    omega
  have hE_hi : ∀ i,
      Reentry.Le (E i) (Reentry.vsmul (quietStepCap a i)
        (Reentry.cnt (DarkSurvival44.bbOf (cs i)) 3)) := by
    intro i r hr
    dsimp only [E, Reentry.vsmul]
    rw [DarkSurvival44.exSum_cnt (cs i) (N i) r hr, Nat.mul_comm]
    refine Nat.mul_le_mul_right _ (hN_cap i _ ?_)
    unfold DarkSurvival44.sOf
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · -- Total lower bound
    have hvN : Reentry.vtotal (Reentry.cntSil z0 c u 44) = Reentry.vtotal (N n) :=
      Finset.sum_congr rfl fun r _ => h44 r
    rw [hvN]
    have hsplit : Reentry.vtotal (Reentry.Dsol bits E D0 n) + Reentry.vtotal (N n) =
        2049 * 2 ^ n := by
      unfold Reentry.vtotal
      rw [← Finset.sum_add_distrib]
      have hc : ∀ r ∈ Finset.range 2049,
          Reentry.Dsol bits E D0 n r + N n r = 2 ^ n := by
        intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [hDsol n r hr']
        exact Nat.sub_add_cancel (hN_le n r hr')
      rw [Finset.sum_const_nat hc, Finset.card_range]
    have hD_tot : Reentry.vtotal (Reentry.Dsol bits E D0 n) ≤
        2 ^ n * (2 ^ a + 1) +
          ∑ i ∈ Finset.range n, quietStepCap a i * (3 * 2 ^ (n - 1 - i)) := by
      have hunr : Reentry.vtotal (Reentry.Dsol bits E D0 n) =
          Reentry.vtotal (Reentry.Ui (Reentry.seg bits 0 n) D0) +
            ∑ i ∈ Finset.range n,
              Reentry.vtotal (Reentry.Ui (Reentry.seg bits (i + 1) (n - 1 - i)) (E i)) := by
        rw [Reentry.Dsol_unroll, Reentry.vtotal_vadd]
        refine congrArg (HAdd.hAdd _) ?_
        unfold Reentry.vtotal Reentry.vsum
        exact Finset.sum_comm
      have hD0_tot : Reentry.vtotal D0 = 2 ^ a + 1 := by
        rw [vtotal_eq_of_agree (q := Reentry.vadd (Reentry.cnt b0 (2 ^ a)) (Reentry.cnt b1 1))
          (fun r hr => h0_eq r hr), Reentry.vtotal_two_bands]
      have hfirst : Reentry.vtotal (Reentry.Ui (Reentry.seg bits 0 n) D0) = 2 ^ n * (2 ^ a + 1) := by
        rw [vtotal_Ui _ (Reentry.seg_le bits hbits 0 n), Reentry.seg_length, hD0_tot]
      rw [hunr, hfirst]
      refine Nat.add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      have hcs_i := Reentry.seg_le bits hbits (i + 1) (n - 1 - i)
      rw [vtotal_Ui _ hcs_i, Reentry.seg_length]
      have hEi : Reentry.vtotal (E i) ≤ quietStepCap a i * 3 := by
        have h1' := vtotal_le_of_Le (hE_hi i)
        rw [Reentry.vtotal_vsmul, Reentry.vtotal_cnt] at h1'
        exact h1'
      calc 2 ^ (n - 1 - i) * Reentry.vtotal (E i)
          ≤ 2 ^ (n - 1 - i) * (quietStepCap a i * 3) := Nat.mul_le_mul_left _ hEi
        _ = quietStepCap a i * (3 * 2 ^ (n - 1 - i)) := by ring
    have h44_pow : 2 ^ 44 = 2 ^ a * 2 ^ n := by
      rw [← Nat.pow_add, han]
    have hu1 : 1 ≤ u := by omega
    have hu' : (u - 1) * 2 ^ a + (2 ^ a + 1) = 2049 := by
      have h1 : (u - 1) * 2 ^ a + 2 ^ a = u * 2 ^ a := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hu1]
      omega
    have hu_id : 2049 * 2 ^ n = (u - 1) * 2 ^ 44 + 2 ^ n * (2 ^ a + 1) := by
      rw [h44_pow, ← hu']
      ring
    exact sub_tot_helper hsplit hD_tot hu_id
  · -- Side lower bound
    intro r hr512 hr1537 hr2049
    rw [h44]
    have hDr := hDsol n r hr2049
    have hNr := hN_le n r hr2049
    have hD_up : Reentry.Dsol bits E D0 n r ≤
        Reentry.ceiling (2 ^ 44) + Reentry.ceiling (2 ^ n) +
          ∑ i ∈ Finset.range n,
            if 3 * 2 ^ (n - 1 - i) ≤ 512 then 0
            else quietStepCap a i * Reentry.ceiling (3 * 2 ^ (n - 1 - i)) := by
      rw [Reentry.Dsol_apply]
      have hcs0 := Reentry.seg_le bits hbits 0 n
      have h0hi : Reentry.Le D0 (Reentry.vadd (Reentry.cnt b0 (2 ^ a)) (Reentry.cnt b1 1)) := by
        intro r' hr'; rw [h0_eq r' hr']; exact le_rfl
      have h0_le := Reentry.Ui_le (Reentry.seg bits 0 n) h0hi r hr2049
      rw [Reentry.Ui_add] at h0_le
      have hb0_up := (Reentry.Ui_cnt_bounds (Reentry.seg bits 0 n) hcs0 b0 (2 ^ a) r hb0 hr2049).2
      have hb1_up := (Reentry.Ui_cnt_bounds (Reentry.seg bits 0 n) hcs0 b1 1 r hb1 hr2049).2
      rw [Reentry.seg_length, show 2 ^ n * 2 ^ a = 2 ^ 44 by
        rw [← Nat.pow_add, Nat.add_comm, han]] at hb0_up
      rw [Reentry.seg_length, Nat.mul_one] at hb1_up
      have hinit : Reentry.Ui (Reentry.seg bits 0 n) D0 r ≤
          Reentry.ceiling (2 ^ 44) + Reentry.ceiling (2 ^ n) := by
        dsimp only [Reentry.vadd] at h0_le
        omega
      refine Nat.add_le_add hinit (Finset.sum_le_sum fun i hi => ?_)
      have hcs_i := Reentry.seg_le bits hbits (i + 1) (n - 1 - i)
      have hEi_le := Reentry.Ui_le (Reentry.seg bits (i + 1) (n - 1 - i)) (hE_hi i) r hr2049
      rw [Reentry.Ui_smul] at hEi_le
      dsimp only [Reentry.vsmul] at hEi_le
      have hbb1 : 1 ≤ DarkSurvival44.bbOf (cs i) := by
        unfold DarkSurvival44.bbOf; split_ifs <;> omega
      by_cases hsmall : 3 * 2 ^ (n - 1 - i) ≤ 512
      · rw [if_pos hsmall]
        have hz_cnt := Ui_cnt_zero_at_512 (Reentry.seg bits (i + 1) (n - 1 - i)) hcs_i
          (DarkSurvival44.bbOf (cs i)) 3 1 2 hbb1
          (by unfold DarkSurvival44.bbOf; split_ifs <;> omega)
          (by unfold DarkSurvival44.bbOf; split_ifs <;> omega)
          (by rw [Reentry.seg_length]; exact hsmall) r hr512 hr1537
        rw [hz_cnt, Nat.mul_zero] at hEi_le
        exact hEi_le
      · rw [if_neg hsmall]
        have hup := (Reentry.Ui_cnt_bounds (Reentry.seg bits (i + 1) (n - 1 - i)) hcs_i
          (DarkSurvival44.bbOf (cs i)) 3 r hbb1 hr2049).2
        rw [Reentry.seg_length, Nat.mul_comm _ 3] at hup
        exact hEi_le.trans (Nat.mul_le_mul_left _ hup)
    exact sub_side_helper hDr hNr hD_up

theorem fullQuietSet_lower_bounds (k : Fin 3) (z : Reentry.Core k) :
    quietTotalLo k ≤ (fullQuietSet k z).card ∧
      ∀ v ∈ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44),
        quietSideLo k ≤ Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v := by
  have han : 7 - k.val + (44 - (7 - k.val)) = 44 := by omega
  have hcore := quiet_lower_core z.1.val (Contacts.fromRoute (Reentry.coreWord k z)).dir
    (Event.width k) (7 - k.val) (44 - (7 - k.val)) z.1.isLt (eventWidth_cert k) han
  refine ⟨?_, ?_⟩
  · have hcard : (fullQuietSet k z).card =
        Reentry.vtotal (Reentry.cntSil z.1.val (Contacts.fromRoute (Reentry.coreWord k z)).dir
          (Event.width k) 44) := card_fullQuietSet_eq k z
    have hlo : quietTotalLo k = (Event.width k - 1) * 2 ^ 44 -
        ∑ i ∈ Finset.range (44 - (7 - k.val)),
          quietStepCap (7 - k.val) i * (3 * 2 ^ (44 - (7 - k.val) - 1 - i)) := by
      unfold quietTotalLo
      try dsimp only
      rw [list_range_sum_eq]
    rw [hlo, hcard]
    exact hcore.1
  · intro v hv
    have hcnt : Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v =
        Reentry.cntSil z.1.val (Contacts.fromRoute (Reentry.coreWord k z)).dir (Event.width k) 44
          (Reentry.sdiff v ((Contacts.fromRoute (Reentry.coreWord k z)).site 44)) :=
      countSite_fullQuietSet_eq k z v
    obtain ⟨hr512, hr1537, hr2049⟩ := sdiff_mem_regions hv
    have hlo : quietSideLo k = 2 ^ (44 - (7 - k.val)) -
        (Reentry.ceiling (2 ^ 44) + Reentry.ceiling (2 ^ (44 - (7 - k.val))) +
          ∑ i ∈ Finset.range (44 - (7 - k.val)),
            if 3 * 2 ^ (44 - (7 - k.val) - 1 - i) ≤ 512 then 0
            else quietStepCap (7 - k.val) i *
              Reentry.ceiling (3 * 2 ^ (44 - (7 - k.val) - 1 - i))) := by
      unfold quietSideLo
      try dsimp only
      rw [list_range_sum_eq]
    rw [hlo, hcnt]
    exact hcore.2 _ hr512 hr1537 hr2049

/-! ### Section 4: Relaxed `[16, 44)` Upper Bounds on `pinnedQuietSet` -/

theorem cntPin_succ (z0 s4 : ℕ) (c : ℕ → Bool) {t : ℕ} (ht : 4 ≤ t) (r : ℕ) :
    cntPin z0 s4 c (t + 1) r = Reentry.dpStep (c t) (cntPin z0 s4 c t) r := by
  have hsub : t + 1 - 4 = (t - 4) + 1 := by omega
  have hK : 2 ^ ((t - 4) + 1) = 2 * 2 ^ (t - 4) := by rw [Nat.pow_succ]; ring
  have hbase : s4 * (2 * 2 ^ (t - 4)) = 2 * (s4 * 2 ^ (t - 4)) := by ring
  have key : ∀ n : ℕ,
      ((if Reentry.Sil z0 c (t + 1) (2 * n) ∧
            Reentry.dif (2 * n) (Reentry.tl z0 c (t + 1)) = r then 1 else 0) +
        (if Reentry.Sil z0 c (t + 1) (2 * n + 1) ∧
            Reentry.dif (2 * n + 1) (Reentry.tl z0 c (t + 1)) = r then 1 else 0)) =
      ∑ d ∈ Finset.range 2049,
        ((if Reentry.OkS (c t) r d false then
            (if Reentry.Sil z0 c t n ∧ Reentry.dif n (Reentry.tl z0 c t) = d then 1 else 0)
          else 0) +
         (if Reentry.OkS (c t) r d true then
            (if Reentry.Sil z0 c t n ∧ Reentry.dif n (Reentry.tl z0 c t) = d then 1 else 0)
          else 0)) := by
    intro n
    have h0 := Reentry.child_ind z0 c t r n false
    have h1 := Reentry.child_ind z0 c t r n true
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h0 h1
    rw [h0, h1, Finset.sum_add_distrib]
    have hD := Reentry.dif_lt n (Reentry.tl z0 c t)
    have hsingle : ∀ b : Bool, ∑ d ∈ Finset.range 2049,
        (if Reentry.OkS (c t) r d b then
          (if Reentry.Sil z0 c t n ∧ Reentry.dif n (Reentry.tl z0 c t) = d then 1 else 0)
         else 0) =
        (if Reentry.Sil z0 c t n ∧ Reentry.OkS (c t) r (Reentry.dif n (Reentry.tl z0 c t)) b
         then 1 else 0) := by
      intro b
      rw [Finset.sum_eq_single (Reentry.dif n (Reentry.tl z0 c t))]
      · by_cases hs : Reentry.Sil z0 c t n <;>
          by_cases ho : Reentry.OkS (c t) r (Reentry.dif n (Reentry.tl z0 c t)) b <;>
          simp [hs, ho]
      · intro d _ hd
        have hne : ¬ (Reentry.dif n (Reentry.tl z0 c t) = d) := fun h => hd h.symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_range.mpr hD) h
    rw [hsingle false, hsingle true]
  unfold Reentry.dpStep cntPin
  rw [hsub, hK, hbase, Reentry.sum_two_mul_range]
  have hrew : ∀ i ∈ Finset.range (2 ^ (t - 4)),
      ((if Reentry.Sil z0 c (t + 1) (2 * (s4 * 2 ^ (t - 4)) + 2 * i) ∧
            Reentry.dif (2 * (s4 * 2 ^ (t - 4)) + 2 * i) (Reentry.tl z0 c (t + 1)) = r
        then 1 else 0) +
       (if Reentry.Sil z0 c (t + 1) (2 * (s4 * 2 ^ (t - 4)) + (2 * i + 1)) ∧
            Reentry.dif (2 * (s4 * 2 ^ (t - 4)) + (2 * i + 1)) (Reentry.tl z0 c (t + 1)) = r
        then 1 else 0)) =
      ∑ d ∈ Finset.range 2049,
        ((if Reentry.OkS (c t) r d false then
            (if Reentry.Sil z0 c t (s4 * 2 ^ (t - 4) + i) ∧
                Reentry.dif (s4 * 2 ^ (t - 4) + i) (Reentry.tl z0 c t) = d then 1 else 0)
          else 0) +
         (if Reentry.OkS (c t) r d true then
            (if Reentry.Sil z0 c t (s4 * 2 ^ (t - 4) + i) ∧
                Reentry.dif (s4 * 2 ^ (t - 4) + i) (Reentry.tl z0 c t) = d then 1 else 0)
          else 0)) := by
    intro i _
    have ha1 : 2 * (s4 * 2 ^ (t - 4)) + 2 * i = 2 * (s4 * 2 ^ (t - 4) + i) := by ring
    have ha2 : 2 * (s4 * 2 ^ (t - 4)) + (2 * i + 1) = 2 * (s4 * 2 ^ (t - 4) + i) + 1 := by ring
    rw [ha1, ha2, key (s4 * 2 ^ (t - 4) + i)]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : Reentry.OkS (c t) r d false <;> simp [h]
  · by_cases h : Reentry.OkS (c t) r d true <;> simp [h]

theorem cntPin_16_le (z0 s4 : ℕ) (c : ℕ → Bool) (r : ℕ) :
    cntPin z0 s4 c 16 r ≤
      Reentry.cnt (s4 * 4096 + 2049 - Reentry.tl z0 c 16 % 2049) 4096 r := by
  let T := Reentry.tl z0 c 16
  let b16 := s4 * 4096 + 2049 - T % 2049
  have hT_mod : T % 2049 < 2049 := Nat.mod_lt T (by norm_num)
  have hdrop : cntPin z0 s4 c 16 r ≤
      ∑ i ∈ Finset.range 4096,
        if Reentry.dif (s4 * 4096 + i) T = r then 1 else 0 := by
    unfold cntPin
    have h12 : 16 - 4 = 12 := rfl
    have hp12 : 2 ^ 12 = 4096 := by norm_num
    rw [h12, hp12]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hd : Reentry.dif (s4 * 4096 + i) T = r
    · have hd' : Reentry.dif (s4 * 4096 + i) (Reentry.tl z0 c 16) = r := hd
      by_cases hs : Reentry.Sil z0 c 16 (s4 * 4096 + i) <;> simp [hs, hd, hd']
    · have hd' : ¬ Reentry.dif (s4 * 4096 + i) (Reentry.tl z0 c 16) = r := hd
      simp [hd, hd']
  refine hdrop.trans (le_of_eq ?_)
  let P16 (i : ℕ) : Prop := Reentry.dif (s4 * 4096 + i) T = r
  have hsum16 :
      (∑ i ∈ Finset.range 4096, if Reentry.dif (s4 * 4096 + i) T = r then 1 else 0) =
        ((Finset.range 4096).filter P16).card := by
    rw [card_filter_eq_sum_ite]
    try exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [hsum16]
  unfold Reentry.cnt
  rw [Reentry.band_eq_filter]
  refine Finset.card_bij (fun i _ => b16 + i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hir, hdif⟩ := mem_filter_iff.mp hi
    have hi_lt : i < 4096 := Finset.mem_range.mp hir
    refine mem_filter_iff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only [P16] at hdif
    rw [← hdif]
    unfold Reentry.dif
    dsimp only [b16]
    omega
  · intro i₁ _ i₂ _ h; omega
  · intro x hx
    obtain ⟨hxI, hxmod⟩ := mem_filter_iff.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hxI
    refine ⟨x - b16, mem_filter_iff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    dsimp only [P16]
    rw [← hxmod]
    unfold Reentry.dif
    dsimp only [b16] at hx1 hx2 ⊢
    omega

/-- Relaxed one-step propagation excluding only the 3 alternate-parent transitions (allowing `d = 0`). -/
private noncomputable def relStep (c : Bool) (N : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 2049,
    ((if ¬ Reentry.Excl d false c ∧ Reentry.ndf d false c = r then N d else 0) +
     (if ¬ Reentry.Excl d true c ∧ Reentry.ndf d true c = r then N d else 0))

private noncomputable def Nrel (cs : ℕ → Bool) (N0 : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => N0
  | m + 1 => relStep (cs m) (Nrel cs N0 m)

private theorem dpStep_le_relStep (c : Bool) (N : ℕ → ℕ) (r : ℕ) :
    Reentry.dpStep c N r ≤ relStep c N r := by
  unfold Reentry.dpStep relStep
  refine Finset.sum_le_sum fun d _ => Nat.add_le_add ?_ ?_
  · by_cases h : Reentry.OkS c r d false
    · rw [if_pos h, if_pos ⟨h.2.1, h.2.2⟩]
    · rw [if_neg h]; exact Nat.zero_le _
  · by_cases h : Reentry.OkS c r d true
    · rw [if_pos h, if_pos ⟨h.2.1, h.2.2⟩]
    · rw [if_neg h]; exact Nat.zero_le _

private theorem relStep_mono (c : Bool) {N M : ℕ → ℕ} (h : Reentry.Le N M) (r : ℕ) :
    relStep c N r ≤ relStep c M r := by
  unfold relStep
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_lt := Finset.mem_range.mp hd
  refine Nat.add_le_add ?_ ?_
  · split_ifs; exact h d hd_lt; exact le_rfl
  · split_ifs; exact h d hd_lt; exact le_rfl

private theorem cntPin_le_Nrel (z0 s4 : ℕ) (c : ℕ → Bool) {N0 : ℕ → ℕ}
    (h0 : Reentry.Le (cntPin z0 s4 c 16) N0) :
    ∀ m, Reentry.Le (cntPin z0 s4 c (16 + m)) (Nrel (fun i => c (16 + i)) N0 m)
  | 0 => h0
  | m + 1 => fun r _ => by
      have hstep : cntPin z0 s4 c (16 + (m + 1)) r =
          Reentry.dpStep (c (16 + m)) (cntPin z0 s4 c (16 + m)) r := by
        rw [← Nat.add_assoc]
        exact cntPin_succ z0 s4 c (by omega) r
      rw [hstep]
      exact (dpStep_le_relStep _ _ r).trans
        (relStep_mono _ (cntPin_le_Nrel z0 s4 c h0 m) r)

private theorem relStep_add_exSum (c : Bool) (N : ℕ → ℕ) {r : ℕ} (hr : r < 2049) :
    relStep c N r + Reentry.exSum c N r = Reentry.U c.toNat N r := by
  have key : ∀ d ∈ Finset.range 2049,
      ((if ¬ Reentry.Excl d false c ∧ Reentry.ndf d false c = r then N d else 0) +
       (if ¬ Reentry.Excl d true c ∧ Reentry.ndf d true c = r then N d else 0)) +
      ((if Reentry.ExS c r d false then N d else 0) +
       (if Reentry.ExS c r d true then N d else 0)) =
      (if Reentry.ndf d false c = r then N d else 0) +
      (if Reentry.ndf d true c = r then N d else 0) := by
    intro d _
    have hsplit : ∀ b : Bool,
        (if ¬ Reentry.Excl d b c ∧ Reentry.ndf d b c = r then N d else 0) +
          (if Reentry.ExS c r d b then N d else 0) =
        (if Reentry.ndf d b c = r then N d else 0) := by
      intro b
      unfold Reentry.ExS
      by_cases hE : Reentry.Excl d b c <;> by_cases hn : Reentry.ndf d b c = r <;> simp [hE, hn]
    rw [← hsplit false, ← hsplit true]
    exact Nat.add_add_add_comm _ _ _ _
  unfold relStep Reentry.exSum
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Reentry.sum_parent N r hr false c, Reentry.sum_parent N r hr true c]
  unfold Reentry.U
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

private theorem Nrel_add_Dsol_eq (cs : ℕ → Bool) (N0 : ℕ → ℕ) :
    ∀ m r, r < 2049 →
      Nrel cs N0 m r +
        Reentry.Dsol (fun i => (cs i).toNat)
          (fun i => Reentry.exSum (cs i) (Nrel cs N0 i)) (fun _ => 0) m r =
      Reentry.Ui (Reentry.seg (fun i => (cs i).toNat) 0 m) N0 r
  | 0, r, _ => by simp [Nrel, Reentry.Dsol, Reentry.seg_zero, Reentry.Ui]
  | m + 1, r, hr => by
      let bits := fun i => (cs i).toNat
      let E := fun i => Reentry.exSum (cs i) (Nrel cs N0 i)
      have p1 : (1025 * (r + bits m)) % 2049 < 2049 := Nat.mod_lt _ (by norm_num)
      have p2 : (1025 * (r + bits m + 2048)) % 2049 < 2049 := Nat.mod_lt _ (by norm_num)
      have ih1 := Nrel_add_Dsol_eq cs N0 m _ p1
      have ih2 := Nrel_add_Dsol_eq cs N0 m _ p2
      have hrec := relStep_add_exSum (cs m) (Nrel cs N0 m) hr
      have hseg : Reentry.Ui (Reentry.seg bits 0 (m + 1)) N0 r =
          Reentry.U (bits m) (Reentry.Ui (Reentry.seg bits 0 m) N0) r := by
        rw [Reentry.Ui_seg_succ, Nat.zero_add]
      have hdsol : Reentry.Dsol bits E (fun _ => 0) (m + 1) r =
          Reentry.U (bits m) (Reentry.Dsol bits E (fun _ => 0) m) r + E m r := rfl
      show relStep (cs m) (Nrel cs N0 m) r + Reentry.Dsol bits E (fun _ => 0) (m + 1) r =
        Reentry.Ui (Reentry.seg bits 0 (m + 1)) N0 r
      rw [hseg, hdsol]
      unfold Reentry.U at hrec ⊢
      dsimp only [bits, E] at ih1 ih2 hrec ⊢
      omega

private theorem sub_helper3 {a b c d s : ℕ} (h1 : a ≤ b) (h2 : b + d = c) (h3 : s ≤ d) :
    a ≤ c - s := by omega

private theorem sub_helper4 {a b d u C s : ℕ} (h1 : a ≤ b) (h2 : b + d = u) (h3 : u ≤ C)
    (h4 : s ≤ d) : a ≤ C - s := by omega

theorem pinnedQuietSet_upper_bounds (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k) :
    (pinnedQuietSet k z p₄).card ≤ pinTotalHi ∧
      ∀ v : Site,
        Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v ≤ pinSideHi := by
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  let s4 := prefix4Tl k p₄
  let T := Reentry.tl z.1.val w.dir 16
  let b16 := s4 * 4096 + 2049 - T % 2049
  have hT_mod : T % 2049 < 2049 := Nat.mod_lt T (by norm_num)
  have hb16 : 1 ≤ b16 := by omega
  let N0 := Reentry.cnt b16 4096
  let cs : ℕ → Bool := fun i => w.dir (16 + i)
  let bits : ℕ → ℕ := fun i => (cs i).toNat
  have hbits : ∀ i, bits i ≤ 1 := fun i => Reentry.toNat_le (cs i)
  let Nr := Nrel cs N0
  let E : ℕ → ℕ → ℕ := fun i => Reentry.exSum (cs i) (Nr i)
  have hEq : ∀ m r, r < 2049 →
      Nr m r + Reentry.Dsol bits E (fun _ => 0) m r =
        Reentry.Ui (Reentry.seg bits 0 m) N0 r :=
    Nrel_add_Dsol_eq cs N0
  have hpin_le : Reentry.Le (cntPin z.1.val s4 w.dir 44) (Nr 28) := by
    exact cntPin_le_Nrel z.1.val s4 w.dir (fun r _ => cntPin_16_le z.1.val s4 w.dir r) 28
  have hUi0_all : ∀ cs' : List ℕ, Reentry.Ui cs' (fun _ => 0) = fun _ => 0 := by
    intro cs'
    induction cs' with
    | nil => rfl
    | cons c' cs' ih =>
        have hu0 : Reentry.U c' (fun _ => 0) = fun _ => 0 := by funext _; rfl
        simp only [Reentry.Ui, hu0, ih]
  have hNr_cap : ∀ j r, r < 2049 → Nr j r ≤ Reentry.ceiling (2 ^ (12 + j)) := by
    intro j r hr
    have he := hEq j r hr
    have hup := (Reentry.Ui_cnt_bounds (Reentry.seg bits 0 j)
      (Reentry.seg_le bits hbits 0 j) b16 4096 r hb16 hr).2
    rw [Reentry.seg_length, show 2 ^ j * 4096 = 2 ^ (12 + j) by
      rw [Nat.pow_add, Nat.mul_comm]; try norm_num] at hup
    exact (Nat.le_add_right _ _).trans (he.le.trans hup)
  have hNr_fl : ∀ m r, (r = 1024 ∨ r = 1025) → pinFloor m ≤ Nr m r := by
    intro m r hr1024
    have hr : r < 2049 := by omega
    have he := hEq m r hr
    have hUi_lo : 2 ^ (12 + m) / 2049 ≤ Reentry.Ui (Reentry.seg bits 0 m) N0 r := by
      have hlo := (Reentry.Ui_cnt_bounds (Reentry.seg bits 0 m)
        (Reentry.seg_le bits hbits 0 m) b16 4096 r hb16 hr).1
      rw [Reentry.seg_length, show 2 ^ m * 4096 = 2 ^ (12 + m) by
        rw [Nat.pow_add, Nat.mul_comm]; try norm_num] at hlo
      exact hlo
    have hD_hi : Reentry.Dsol bits E (fun _ => 0) m r ≤
        ∑ j ∈ Finset.range m,
          if 3 * 2 ^ (m - 1 - j) ≤ 1024 then 0
          else Reentry.ceiling (2 ^ (12 + j)) * Reentry.ceiling (3 * 2 ^ (m - 1 - j)) := by
      rw [Reentry.Dsol_apply, hUi0_all, Nat.zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcs_j := Reentry.seg_le bits hbits (j + 1) (m - 1 - j)
      have hEj_hi : Reentry.Le (E j)
          (Reentry.vsmul (Reentry.ceiling (2 ^ (12 + j)))
            (Reentry.cnt (DarkSurvival44.bbOf (cs j)) 3)) := by
        intro r' hr'
        dsimp only [E, Reentry.vsmul]
        rw [DarkSurvival44.exSum_cnt (cs j) (Nr j) r' hr', Nat.mul_comm]
        refine Nat.mul_le_mul_right _ (hNr_cap j _ ?_)
        unfold DarkSurvival44.sOf
        split_ifs <;> norm_num
      have hEj_le := Reentry.Ui_le (Reentry.seg bits (j + 1) (m - 1 - j)) hEj_hi r hr
      rw [Reentry.Ui_smul] at hEj_le
      dsimp only [Reentry.vsmul] at hEj_le
      have hbb1 : 1 ≤ DarkSurvival44.bbOf (cs j) := by
        unfold DarkSurvival44.bbOf; split_ifs <;> omega
      by_cases hsmall : 3 * 2 ^ (m - 1 - j) ≤ 1024
      · rw [if_pos hsmall]
        have hz_cnt := Reentry.Ui_cnt_zero_at (Reentry.seg bits (j + 1) (m - 1 - j)) hcs_j
          (DarkSurvival44.bbOf (cs j)) 3 1 2 hbb1
          (by unfold DarkSurvival44.bbOf; split_ifs <;> omega)
          (by unfold DarkSurvival44.bbOf; split_ifs <;> omega)
          (by rw [Reentry.seg_length]; exact hsmall) r hr1024
        rw [hz_cnt, Nat.mul_zero] at hEj_le
        exact hEj_le
      · rw [if_neg hsmall]
        have hup := (Reentry.Ui_cnt_bounds (Reentry.seg bits (j + 1) (m - 1 - j)) hcs_j
          (DarkSurvival44.bbOf (cs j)) 3 r hbb1 hr).2
        rw [Reentry.seg_length, Nat.mul_comm _ 3] at hup
        exact hEj_le.trans (Nat.mul_le_mul_left _ hup)
    unfold pinFloor
    rw [list_range_sum_eq]
    omega
  have hE_lo : ∀ i,
      Reentry.Le (Reentry.vsmul (pinFloor i)
        (Reentry.cnt (DarkSurvival44.bbOf (cs i)) 3)) (E i) := by
    intro i r hr
    dsimp only [E, Reentry.vsmul]
    rw [DarkSurvival44.exSum_cnt (cs i) (Nr i) r hr, Nat.mul_comm]
    refine Nat.mul_le_mul_left _ (hNr_fl i _ ?_)
    unfold DarkSurvival44.sOf
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · -- Total upper bound |Q_p| ≤ pinTotalHi
    rw [card_pinnedQuietSet_eq]
    have hle_tot : Reentry.vtotal (cntPin z.1.val s4 w.dir 44) ≤ Reentry.vtotal (Nr 28) :=
      Finset.sum_le_sum fun r hr => hpin_le r (Finset.mem_range.mp hr)
    have htot_eq : Reentry.vtotal (Nr 28) +
        Reentry.vtotal (Reentry.Dsol bits E (fun _ => 0) 28) = 2 ^ 40 := by
      unfold Reentry.vtotal
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun r hr => hEq 28 r (Finset.mem_range.mp hr))]
      change Reentry.vtotal (Reentry.Ui (Reentry.seg bits 0 28) N0) = 2 ^ 40
      rw [vtotal_Ui _ (Reentry.seg_le bits hbits 0 28), Reentry.seg_length,
        Reentry.vtotal_cnt]
      norm_num
    have hD_lo : (∑ i ∈ Finset.range 28, pinFloor i * (3 * 2 ^ (27 - i))) ≤
        Reentry.vtotal (Reentry.Dsol bits E (fun _ => 0) 28) := by
      rw [Reentry.Dsol_unroll, hUi0_all, Reentry.vtotal_vadd]
      have hv0 : Reentry.vtotal (fun _ => 0) = 0 := by simp [Reentry.vtotal]
      rw [hv0, Nat.zero_add]
      have hcomm : Reentry.vtotal (Reentry.vsum (Finset.range 28)
          (fun i => Reentry.Ui (Reentry.seg bits (i + 1) (28 - 1 - i)) (E i))) =
          ∑ i ∈ Finset.range 28,
            Reentry.vtotal (Reentry.Ui (Reentry.seg bits (i + 1) (28 - 1 - i)) (E i)) := by
        unfold Reentry.vtotal Reentry.vsum
        exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs_i := Reentry.seg_le bits hbits (i + 1) (28 - 1 - i)
      rw [vtotal_Ui _ hcs_i, Reentry.seg_length]
      have hEi : pinFloor i * 3 ≤ Reentry.vtotal (E i) := by
        have h1' := vtotal_le_of_Le (hE_lo i)
        rw [Reentry.vtotal_vsmul, Reentry.vtotal_cnt] at h1'
        exact h1'
      have h27 : 28 - 1 - i = 27 - i := rfl
      rw [h27]
      calc pinFloor i * (3 * 2 ^ (27 - i))
          = 2 ^ (27 - i) * (pinFloor i * 3) := by ring
        _ ≤ 2 ^ (27 - i) * Reentry.vtotal (E i) := Nat.mul_le_mul_left _ hEi
    unfold pinTotalHi
    rw [list_range_sum_eq]
    exact sub_helper3 hle_tot htot_eq hD_lo
  · -- Per-site upper bound |Q_p(v)| ≤ pinSideHi
    intro v
    rw [countSite_pinnedQuietSet_eq]
    let r := Reentry.sdiff v (w.site 44)
    have hr2049 : r < 2049 := Nat.mod_lt _ (by norm_num)
    have hle_r := hpin_le r hr2049
    have he28 := hEq 28 r hr2049
    have hUi_hi : Reentry.Ui (Reentry.seg bits 0 28) N0 r ≤ Reentry.ceiling (2 ^ 40) := by
      have hup := (Reentry.Ui_cnt_bounds (Reentry.seg bits 0 28)
        (Reentry.seg_le bits hbits 0 28) b16 4096 r hb16 hr2049).2
      rw [Reentry.seg_length, show 2 ^ 28 * 4096 = 2 ^ 40 by norm_num] at hup
      exact hup
    have hD_lo : (∑ i ∈ Finset.range 28, pinFloor i * ((3 * 2 ^ (27 - i)) / 2049)) ≤
        Reentry.Dsol bits E (fun _ => 0) 28 r := by
      rw [Reentry.Dsol_apply, hUi0_all, Nat.zero_add]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs_i := Reentry.seg_le bits hbits (i + 1) (28 - 1 - i)
      have hbb1 : 1 ≤ DarkSurvival44.bbOf (cs i) := by
        unfold DarkSurvival44.bbOf; split_ifs <;> omega
      have hfl := Reentry.Ui_ge_floor (Reentry.seg bits (i + 1) (28 - 1 - i)) hcs_i
        (DarkSurvival44.bbOf (cs i)) 3 (pinFloor i) (E i) (hE_lo i) hbb1 r hr2049
      rw [Reentry.seg_length, Nat.mul_comm _ 3] at hfl
      exact hfl
    unfold pinSideHi
    rw [list_range_sum_eq]
    exact sub_helper4 hle_r he28 hUi_hi hD_lo

/-! ### Section 5: Ratio Bounds (`pairEtaOf`), `QuietHistory`, and Flat-Test Domination -/

/-- Prefix dominance ratio `η = ρ · 2^40 / ((u - 1) · 2^44) = 40 / (39 · 16 · (u - 1))`. -/
def pairEtaOf (k : Fin 3) : ℚ :=
  rho * (2 : ℚ) ^ 40 / (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44)

theorem pairEtaOf_nonneg (k : Fin 3) : 0 ≤ pairEtaOf k := by
  unfold pairEtaOf rho
  positivity

/-- Equation (1), total part: `|Q_p| ≤ η |Q|`. -/
theorem pinnedQuietSet_card_le (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k) :
    ((pinnedQuietSet k z p₄).card : ℚ) ≤ pairEtaOf k * ((fullQuietSet k z).card : ℚ) := by
  have hlo : (quietTotalLo k : ℚ) ≤ ((fullQuietSet k z).card : ℚ) :=
    Nat.cast_le.mpr (fullQuietSet_lower_bounds k z).1
  have hhi : ((pinnedQuietSet k z p₄).card : ℚ) ≤ (pinTotalHi : ℚ) :=
    Nat.cast_le.mpr (pinnedQuietSet_upper_bounds k z p₄).1
  have hcert : (39 : ℚ) * (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) * (pinTotalHi : ℚ) ≤
      (40 : ℚ) * (2 : ℚ) ^ 40 * (quietTotalLo k : ℚ) := by
    exact_mod_cast (pin_ratio_cert k).1
  have hden_pos : (0 : ℚ) < ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 :=
    mul_pos (Nat.cast_pos.mpr (width_sub_one_pos k)) (by positivity)
  refine hhi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlo (pairEtaOf_nonneg k)))
  unfold pairEtaOf rho
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- Equation (1), side part: `|Q_p(v)| ≤ η |Q(v)|` for every `v ∈ regions c`. -/
theorem pinnedQuietSet_side_le (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k)
    {v : Site} (hv : v ∈ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44)) :
    (Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v : ℚ) ≤
      pairEtaOf k * (Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v : ℚ) := by
  have hlo : (quietSideLo k : ℚ) ≤
      (Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v : ℚ) :=
    Nat.cast_le.mpr ((fullQuietSet_lower_bounds k z).2 v hv)
  have hhi : (Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v : ℚ) ≤
      (pinSideHi : ℚ) :=
    Nat.cast_le.mpr ((pinnedQuietSet_upper_bounds k z p₄).2 v)
  have hcert : (39 : ℚ) * (((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44) * (pinSideHi : ℚ) ≤
      (40 : ℚ) * (2 : ℚ) ^ 40 * (quietSideLo k : ℚ) := by
    exact_mod_cast (pin_ratio_cert k).2
  have hden_pos : (0 : ℚ) < ((Event.width k - 1 : ℕ) : ℚ) * (2 : ℚ) ^ 44 :=
    mul_pos (Nat.cast_pos.mpr (width_sub_one_pos k)) (by positivity)
  refine hhi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlo (pairEtaOf_nonneg k)))
  unfold pairEtaOf rho
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- `fullQuietSet k z` satisfies `QuietHistory k z 11`. -/
theorem fullQuietSet_quietHistory (k : Fin 3) (z : Reentry.Core k) :
    QuietHistory k z 11 (fullQuietSet k z) := by
  have hpos : 0 < (fullQuietSet k z).card :=
    lt_of_lt_of_le (quietTotalLo_pos k) (fullQuietSet_lower_bounds k z).1
  refine ⟨Finset.card_pos.mp hpos, ?_, ?_⟩
  · exact Reentry.injectionSparse (Reentry.routeOf k) (fun x _ y _ => (Reentry.canonical k).2 x y)
  · intro x hx
    obtain ⟨hne, hdark⟩ := (mem_fullQuietSet k z x).mp hx
    exact ⟨hne, fullQuietSet_off_center_44 k z hx, hdark⟩

private theorem offCenter_sum_flat (k : Fin 3) (c : Site)
    (X : Finset (Reentry.Core k))
    (hoff : ∀ x ∈ X, (Reentry.routeOf k x).site 44 ≠ c)
    (F : Site → ℚ)
    (hflat : ∀ s, s ≠ c → s ∉ PhysicalRanks.regions c → F s = F (c + 1)) :
    (∑ x ∈ X, F ((Reentry.routeOf k x).site 44)) =
      (X.card : ℚ) * F (c + 1) +
        ∑ v ∈ PhysicalRanks.regions c,
          (Reentry.countSite (Reentry.routeOf k) X v : ℚ) * (F v - F (c + 1)) := by
  have h1 : (∑ x ∈ X, F ((Reentry.routeOf k x).site 44)) =
      ∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * F s := by
    rw [← Finset.sum_fiberwise (s := X) (g := fun x => (Reentry.routeOf k x).site 44)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter_iff.mp hx).2]),
      Finset.sum_const]
    simp [Reentry.countSite, nsmul_eq_mul]
  have htot : (∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ)) = (X.card : ℚ) := by
    have hnat : ∑ s : Site, Reentry.countSite (Reentry.routeOf k) X s = X.card := by
      unfold Reentry.countSite
      exact (Finset.card_eq_sum_card_fiberwise
        (f := fun x => (Reentry.routeOf k x).site 44) (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast hnat
  have hsplit : (∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * F s) =
      (X.card : ℚ) * F (c + 1) +
        ∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * (F s - F (c + 1)) := by
    have hrew : (∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * F s) =
        ∑ s : Site, ((Reentry.countSite (Reentry.routeOf k) X s : ℚ) * F (c + 1) +
          (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * (F s - F (c + 1))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, htot]
  have hcen0 : Reentry.countSite (Reentry.routeOf k) X c = 0 := by
    unfold Reentry.countSite
    rw [Finset.card_eq_zero, filter_eq_empty_iff']
    exact hoff
  have hsupp : (∑ s : Site, (Reentry.countSite (Reentry.routeOf k) X s : ℚ) * (F s - F (c + 1))) =
      ∑ v ∈ PhysicalRanks.regions c,
        (Reentry.countSite (Reentry.routeOf k) X v : ℚ) * (F v - F (c + 1)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    by_cases hsc : s = c
    · subst hsc
      rw [hcen0, Nat.cast_zero, zero_mul]
    · rw [hflat s hsc hs, sub_self, mul_zero]
  rw [h1, hsplit, hsupp]

attribute [local irreducible] PhysicalRanks.regions

/-- Prefix comparison on quiet helpers for any off-center flat monotone site test `F`. -/
theorem pinnedQuiet_sum_le (k : Fin 3) (z : Reentry.Core k)
    (p₄ : Reentry.Prefix4 k) (F : Site → ℚ)
    (hF0 : 0 ≤ F ((Contacts.fromRoute (Reentry.coreWord k z)).site 44 + 1))
    (hflat : ∀ s, s ≠ (Contacts.fromRoute (Reentry.coreWord k z)).site 44 →
      s ∉ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44) →
      F s = F ((Contacts.fromRoute (Reentry.coreWord k z)).site 44 + 1))
    (hmono : ∀ v ∈ PhysicalRanks.regions ((Contacts.fromRoute (Reentry.coreWord k z)).site 44),
      F ((Contacts.fromRoute (Reentry.coreWord k z)).site 44 + 1) ≤ F v) :
    (∑ x ∈ pinnedQuietSet k z p₄, F ((Reentry.routeOf k x).site 44)) ≤
      pairEtaOf k * ∑ x ∈ fullQuietSet k z, F ((Reentry.routeOf k x).site 44) := by
  let c := (Contacts.fromRoute (Reentry.coreWord k z)).site 44
  have hoffQ : ∀ x ∈ fullQuietSet k z, (Reentry.routeOf k x).site 44 ≠ c :=
    fun _ hx => fullQuietSet_off_center_44 k z hx
  have hoffP : ∀ x ∈ pinnedQuietSet k z p₄, (Reentry.routeOf k x).site 44 ≠ c :=
    fun x hx => hoffQ x ((mem_pinnedQuietSet k z p₄ x).mp hx).1
  rw [offCenter_sum_flat k c (pinnedQuietSet k z p₄) hoffP F hflat,
    offCenter_sum_flat k c (fullQuietSet k z) hoffQ F hflat]
  have h1 : ((pinnedQuietSet k z p₄).card : ℚ) * F (c + 1) ≤
      (pairEtaOf k * ((fullQuietSet k z).card : ℚ)) * F (c + 1) :=
    mul_le_mul_of_nonneg_right (pinnedQuietSet_card_le k z p₄) hF0
  have h2 : (∑ v ∈ PhysicalRanks.regions c,
        (Reentry.countSite (Reentry.routeOf k) (pinnedQuietSet k z p₄) v : ℚ) *
          (F v - F (c + 1))) ≤
      ∑ v ∈ PhysicalRanks.regions c,
        (pairEtaOf k * (Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v : ℚ)) *
          (F v - F (c + 1)) := by
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_right (pinnedQuietSet_side_le k z p₄ hv)
        (sub_nonneg.mpr (hmono v hv))
  have hfactor :
      (pairEtaOf k * ((fullQuietSet k z).card : ℚ)) * F (c + 1) +
        (∑ v ∈ PhysicalRanks.regions c,
          (pairEtaOf k * (Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v : ℚ)) *
            (F v - F (c + 1))) =
      pairEtaOf k *
        (((fullQuietSet k z).card : ℚ) * F (c + 1) +
          ∑ v ∈ PhysicalRanks.regions c,
            (Reentry.countSite (Reentry.routeOf k) (fullQuietSet k z) v : ℚ) *
              (F v - F (c + 1))) := by
    rw [mul_add, ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [h1, h2, hfactor]

end
end Uniform2754.ChainDetailed.Product
