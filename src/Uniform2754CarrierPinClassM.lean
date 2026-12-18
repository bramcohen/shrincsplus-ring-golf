import Uniform2754HighLoadCarrierPinClose
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

/-! ### A class-aware carrier price (DRAFT, not built)

**Why.**  `carrier_price_pin_index` (Uniform2754HighLoadCarrierPinClose.lean:291) concludes
`tested k n j _ m (CarrierBridge.price … rate)` with a price that sums `rate i` over **every**
key index `i : PinIndex n j`.  The class `m` reaches `transfer'` (HighLoadCarrierTapeBridge.lean:52)
only through the win set `wins k n j m` (Uniform2753CarrierBridge.lean:20, a filter by
`completeClass j (span j) _ m`), in `fits` and `one`.  The index type, pools, events, rates,
copies and `price` are all class-free, so one price covers every class.

**Where `m` lives.**  `piece k n j m` (ChainRepairPhysicalClasses.lean:21) depends on `m` only
through `completeClass … m` (HighSourceOrbitClasses.lean:13): `classOf (selected …).length = m`,
with `classOf len = min 8 (len - 3)` (`:11`).  Not through a marker pool, a mass or a marker
price.  (`m : Option Bool` in `markerPool`/`markerPrice` is the *marker*, not the class.)
`menuValid` (HighSourceMenu.lean:20) gives `length = (owners xs).card + (repeatedSet xs).card`
with `(repeatedSet xs).card ≤ 2`: the Lean twin of the Python class `m_py = c + h` (alias count
`c ≤ 2` plus fresh degree `h`), Bulk.py:131 `z[c:c+q+1] += p[c]*mult/1024**c`, read at
Bulk.py:139 as `row[m]` (or `2*sum(row[11:])` for the tail class, Lean class 8).

**The change.**  Nothing is edited.  The class enters as a *filter on the existing sum*:
`priceOn … rate I = price … (classRate I rate)`, i.e. `rate` restricted to an index set `I`.
`transferOn'` is `transfer'` applied to the events `fun i z => i ∈ I ∧ P i z`; its only new
obligation is `cls : ∀ z ∈ wins k n j m, (encode z).1 ∈ I`.  The proof of `carrier_price_pin`
is reused verbatim (only `transfer'` becomes `transferOn'`).

**The class-aware price** is the `classImage` route: `priceOn … (pinRate n j s W) (classImage …)`,
the price restricted to `classImage`, the image of the class-`m` wins under the encode's key
index.  `PinClass` is `mem_image_of_mem`, so `carrier_price_pin_index_image` is sorry-free.  It
is class-aware and `0` on an empty class (`classImage_empty`, `priceOn_empty`), but not closed
form.  `priceOn_mono` makes any superset of `classImage` sound as well; only its `PinClass`
must be proved.

**Route 2 removed** (closed-form index set from `OwnersHot`; see the note above `owners_class`). -/

/-! ### Generic: the class filter on `CarrierBridge.price` -/

namespace Forest.Physical.CarrierBridge
open Return.OrbitBill Coins Coins.Account PhysicalRanks Paired

variable {p : ℕ} {J : Type} [Fintype J]

/-- The rate restricted to the index set `I` (zero outside). -/
def classRate (I : Finset J) (rate : J → ℚ) (i : J) : ℚ :=
  if i ∈ I then rate i else 0

/-- **The class-filtered price**: `price` with the rate restricted to `I`. -/
def priceOn (k : Fin 3) (n p : ℕ) (copies : J → ℕ) (rate : J → ℚ) (I : Finset J) : ℚ :=
  price k n p copies (classRate I rate)

/-- `priceOn` is the `price` sum over `I` only. -/
theorem priceOn_eq_sum (k : Fin 3) (n p : ℕ) (copies : J → ℕ) (rate : J → ℚ) (I : Finset J) :
    priceOn k n p copies rate I = Load.unitCap k * ((∑ i ∈ I, rate i * Fintype.card (DrawRanks p) *
      Fintype.card Tape * copies i) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  unfold priceOn price classRate
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype J] in
theorem classRate_mono {I I' : Finset J} (hI : I ⊆ I') {rate : J → ℚ} (hr : ∀ i, 0 ≤ rate i)
    (i : J) : classRate I rate i ≤ classRate I' rate i := by
  unfold classRate
  by_cases h : i ∈ I
  · rw [if_pos h, if_pos (hI h)]
  · rw [if_neg h]
    split_ifs
    · exact hr i
    · exact le_rfl

/-- A larger index set gives a larger price (rates nonnegative). -/
theorem priceOn_mono (k : Fin 3) (n p : ℕ) (copies : J → ℕ) {rate : J → ℚ}
    (hr : ∀ i, 0 ≤ rate i) {I I' : Finset J} (hI : I ⊆ I') :
    priceOn k n p copies rate I ≤ priceOn k n p copies rate I' := by
  unfold priceOn price
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (classRate_mono hI hr i)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The class price never exceeds the old class-free price (rates nonnegative). -/
theorem priceOn_le_price (k : Fin 3) (n p : ℕ) (copies : J → ℕ) {rate : J → ℚ}
    (hr : ∀ i, 0 ≤ rate i) (I : Finset J) :
    priceOn k n p copies rate I ≤ price k n p copies rate := by
  have e : classRate (Finset.univ : Finset J) rate = rate :=
    funext fun i => by simp [classRate]
  calc priceOn k n p copies rate I ≤ priceOn k n p copies rate Finset.univ :=
        priceOn_mono k n p copies hr (Finset.subset_univ I)
    _ = price k n p copies rate := by rw [priceOn, e]

/-- An empty class index prices at `0` (the `z = 0` cells). -/
theorem priceOn_empty (k : Fin 3) (n p : ℕ) (copies : J → ℕ) (rate : J → ℚ) :
    priceOn k n p copies rate ∅ = 0 := by
  rw [priceOn_eq_sum]
  simp

/-- An encode entry whose index lies in `I` is an entry for the `I`-filtered events. -/
theorem entries'_on (S : J → Tape → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) (I : Finset J) {e : Σ _ : J, Round p × ℕ}
    (he : e ∈ entries' S P copies) (hI : e.1 ∈ I) :
    e ∈ entries' S (fun i z => i ∈ I ∧ P i z) copies := by
  unfold entries' possible' at he ⊢
  simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and] at he ⊢
  exact ⟨⟨he.1.1, hI, he.1.2⟩, he.2⟩

omit [Fintype J] in
/-- `paid` for the `I`-filtered events against the `I`-restricted rate. -/
theorem paid_on (S : J → Tape → Fin p → Finset Seed) (P : J → Round p → Prop)
    (rate : J → ℚ) (I : Finset J)
    (paid : ∀ i, wholeMean' (S i) (fun z => Contacts.Masks.ind (P i z)) ≤ rate i) (i : J) :
    wholeMean' (S i) (fun z => Contacts.Masks.ind (i ∈ I ∧ P i z)) ≤ classRate I rate i := by
  by_cases h : i ∈ I
  · simpa only [classRate, h, true_and, ↓reduceIte] using paid i
  · have e : (fun z => Contacts.Masks.ind (i ∈ I ∧ P i z)) = fun _ => (0 : ℚ) := by
      funext z
      simp [Contacts.Masks.ind, h]
    rw [e, classRate, if_neg h]
    simp [wholeMean', avg]

/-- **`transfer'` with a class index.**  Same inputs as `transfer'` plus `cls`: every class-`m`
win is encoded into an index of `I`.  The conclusion prices only `I`. -/
theorem transferOn' (k : Fin 3) (n j : ℕ) (hi : j < 44) (m : Fin 9)
    (S : J → Tape → Fin p → Finset Seed) (P : J → Round p → Prop)
    (copies : J → ℕ) (rate : J → ℚ) (I : Finset J)
    (encode : Bucket n × Ticket → (Σ _ : J, Round p × ℕ))
    (fits : ∀ z ∈ wins k n j m, encode z ∈ entries' S P copies)
    (cls : ∀ z ∈ wins k n j m, (encode z).1 ∈ I)
    (one : Set.InjOn encode (wins k n j m : Set (Bucket n × Ticket)))
    (paid : ∀ i, wholeMean' (S i) (fun z => Contacts.Masks.ind (P i z)) ≤ rate i) :
    tested k n j hi m (priceOn k n p copies rate I) :=
  transfer' k n j hi m S (fun i z => i ∈ I ∧ P i z) copies (classRate I rate) encode
    (fun z hz => entries'_on S P copies I (fits z hz) (cls z hz)) one
    (paid_on S P rate I paid)

#print axioms priceOn_eq_sum
#print axioms priceOn_mono
#print axioms priceOn_le_price
#print axioms priceOn_empty
#print axioms transferOn'
end Forest.Physical.CarrierBridge

/-! ### The pin close with a class index -/

namespace Coins.Account.CarrierClose
open Rolling Colors CarrierTapePaid

/-- **`carrier_price_pin` with a class index `I`.**  The body is `carrier_price_pin`'s, with
`transfer'` replaced by `transferOn'` and the extra input `cls`. -/
theorem carrier_price_pin_on {J : Type} [Fintype J] {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (dates : PinDates j s) (wave : WaveCap n q f)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (idx : Bucket n × Ticket → J)
    (roles : PinRoles j H V) (fallback : PinFallback j s H V K)
    (pool : PinPools k j s m (by have := dates.h26; omega) H V K idx)
    (I : Finset J) (cls : ∀ z ∈ Forest.Physical.CarrierBridge.wins k n j m, idx z ∈ I)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by have := dates.h26; omega) m
      (Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1))
        (fun i => CarrierTapePaid.rateOf' (fun t l => rolePool j s t (V i l) (K i l) (H i l))
          (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l)) (H i) s
          (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d)) I) :=
  have h35 : j ≤ 35 := by have := dates.h26; omega
  Forest.Physical.CarrierBridge.transferOn' k n j (by omega) m
    (fun i t l => rolePool j s t (V i l) (K i l) (H i l))
    (fun i z => allEvent univ s j q f (CarrierPaid.datesFrom s) (H i) z) (fun _ => n*64^(n+1))
    (fun i => CarrierTapePaid.rateOf' (fun t l => rolePool j s t (V i l) (K i l) (H i l))
      (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l)) (H i) s
      (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))
    I
    (fun z => ⟨idx z,
      (CarrierEncode.roundOf j z.1 z.2 (rolesOf k h35 z.1 z.2),0+n*CarrierEncode.ownerCode z)⟩)
    (fun z hz => CarrierEncode.fits_of_event'' (fun i t l => rolePool j s t (V i l) (K i l) (H i l))
      (fun _ => univ) H (fun _ => j) (idx z) 0 dates.h4 dates.hs dates.hB dates.h26
      (rolesOf_first k h35 z.1 z.2) (wins_regular hz) (pool z hz).1
      (fun _ _ => domUniv (Finset.filter_subset _ _))
      (pool z hz).2 hn)
    cls
    (CarrierEncode.encode_injOn idx (fun _ => 0) (rolesOf k h35) (fun _ _ => hn))
    (fun i => paidClose' (fun i t l => rolePool j s t (V i l) (K i l) (H i l)) (fun _ => univ) H
      (fun i _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l))
      dates.h26 dates.h4 dates.hs wave
      (roleAccounts_allowed n s j (by omega) (by have := dates.hs; omega) dates.hB H V K roles
        fallback) g M W bound i)

/-! ### The key index with a class index -/

/-- The rate of a key index (the summand of `carrier_price_pin_index`). -/
def pinRate (n j s : ℕ) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (i : PinIndex n j) : ℚ :=
  CarrierTapePaid.rateOf' (fun t l => rolePool j s t (pinRole i l) (pinK j s i l) (pinHot i l))
    (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (pinRole i l) (pinK j s i l)) (pinHot i l))
    (pinHot i) s (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d)

/-- **The class input.**  Every class-`m` win is encoded into a key index of `I`. -/
def PinClass {n : ℕ} (k : Fin 3) (B s : ℕ) (m : Fin 9) (h35 : B ≤ 35)
    (I : Finset (PinIndex n B)) : Prop :=
  ∀ z ∈ Forest.Physical.CarrierBridge.wins k n B m, pinIndex B s z (rolesOf k h35 z.1 z.2) ∈ I

/-- **`carrier_price_pin_index` with a class index**: inputs (1)-(3) proved as before, (4) and
`PinClass` left as hypotheses. -/
theorem carrier_price_pin_index_on {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (dates : PinDates j s) (wave : WaveCap n q f)
    (I : Finset (PinIndex n j)) (cls : PinClass k j s m (by have := dates.h26; omega) I)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by have := dates.h26; omega) m
      (Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s W) I) :=
  have h35 : j ≤ 35 := by have := dates.h26; omega
  carrier_price_pin_on k m hn dates wave pinHot pinRole (pinK j s)
    (fun z => pinIndex j s z (rolesOf k h35 z.1 z.2)) (pinRoles_index n j)
    (pinFallback_marker j s dates.hB pinHot pinRole pinBit) (pinPools_index k m h35) I cls
    g M W bound

/-! ### The class-aware price: the image of the class-`m` wins (sorry-free, not closed form) -/

def classImage {n : ℕ} (k : Fin 3) (B s : ℕ) (m : Fin 9) (h35 : B ≤ 35) :
    Finset (PinIndex n B) :=
  (Forest.Physical.CarrierBridge.wins k n B m).image fun z => pinIndex B s z (rolesOf k h35 z.1 z.2)

theorem pinClass_image {n : ℕ} (k : Fin 3) (B s : ℕ) (m : Fin 9) (h35 : B ≤ 35) :
    PinClass (n:=n) k B s m h35 (classImage k B s m h35) :=
  fun _ hz => Finset.mem_image_of_mem _ hz

theorem classImage_empty {n : ℕ} (k : Fin 3) (B s : ℕ) (m : Fin 9) (h35 : B ≤ 35)
    (h : Forest.Physical.CarrierBridge.wins k n B m = ∅) :
    classImage (n:=n) k B s m h35 = ∅ := by
  rw [classImage, h, Finset.image_empty]

theorem carrier_price_pin_index_image {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (dates : PinDates j s) (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by have := dates.h26; omega) m
      (Forest.Physical.CarrierBridge.priceOn k n n (fun _ => n*64^(n+1)) (pinRate n j s W)
        (classImage k j s m (by have := dates.h26; omega))) :=
  carrier_price_pin_index_on k m hn dates wave _ (pinClass_image k j s m _) g M W bound

/-! ### The owner count of a class-`m` win

Route 2 (a closed-form index set from `OwnersHot`: owner lanes hot at `s`) was removed: owner
lanes are pinned at their mark dates, not at `s`, so `OwnersHot` is likely false
(Uniform2754CarrierOwnersHot.md).  `owners_class` does not depend on it and is kept. -/

/-- **A class-`m` win has at least `m + 1` owner lanes** (`counted`, `menuValid`):
`length = owners + repeats`, `repeats ≤ 2`, `length = m + 3` (`m < 8`) or `≥ 11` (`m = 8`). -/
theorem owners_class {k : Fin 3} {n j : ℕ} {m : Fin 9} {z : Bucket n × Ticket}
    (hz : z ∈ Forest.Physical.CarrierBridge.wins k n j m) :
    m.val + 1 ≤ (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.owners
      (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.selected k n j
        (Forest.Physical.span j) (Forest.Physical.span_le j) z.2 z.1)).card := by
  have hc := (Finset.mem_filter.mp hz).2
  obtain ⟨_, c1, c2⟩ :=
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill.counted
      k n j (Forest.Physical.span j) (Forest.Physical.span_le j) z.2 z.1 m hc
  obtain ⟨_, _, hr, hl, _⟩ :=
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.menuValid
      k n j (Forest.Physical.span j) (Forest.Physical.span_le j) z.2 _
      (Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩, rfl⟩)
  have := m.isLt
  rcases Nat.lt_or_ge m.val 8 with h | h
  · have := c1 h
    omega
  · have := c2 (by omega)
    omega

#print axioms carrier_price_pin_on
#print axioms carrier_price_pin_index_on
#print axioms carrier_price_pin_index_image
#print axioms owners_class
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
