import Uniform2754HighLoadCarrierTapeClose
import Uniform2754HighLoadCarrierPinPaid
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

/-! ### The start-side carrier close with role-indexed, pin-priced pools

`carrier_price_pin` is `carrier_price'` (Uniform2754HighLoadCarrierTapeClose.lean) with the
2^46 site accounts replaced by the role-indexed pools and pin-priced center accounts of
Uniform2754HighLoadCarrierPinPaid.lean: the pool of lane `l` of index `i` is
`rolePool B s t (V i l) (K i l) (H i l)` and its account is
`siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)`.  The index type `J` is a
parameter; the encode sends a win `z` to `idx z`.

Its inputs are named, so the gap sheet can list what is proved and what is assumed:

1. `PinRoles`: every hot lane of every index has an `allowed` role with `lag ≤ 10`.
2. `PinFallback`: a near-marked (`K ≠ none`) center role has `B < s`, i.e. the near-marked
   center role at `s = B` takes fallback (A) and is priced with the ordinary marker.
3. `PinPools`: the encode's hot vector is `hotOf`, and every encode seed lies in its lane's
   role pool.
4. `PinDates` (`B ≤ 26`, `s % 4 = 0`, `s ≤ 36`, `B ≤ s`), `WaveCap`, `BinBound`.

For the key index `PinIndex n B` (per lane: cold, or an `allowed` lag/offset key with a bit),
(1) is `pinRoles_index`, (2) is `pinFallback_marker` for the marker choice `pinMarker`
(`none` exactly when `v.lag = 0 ∧ v.offset = 0 ∧ s = B`), and (3) is `pinIndex_pools`, from
the first-contact roles (`fc_allowed`, through `CarrierFirst.fc_cover`) and
`start_mem_role` / `start_mem_near`.  `carrier_price_pin_index` is the result with only (4)
left as hypotheses. -/

namespace Coins.Account.CarrierClose
open Rolling Colors CarrierTapePaid

/-! ### The named inputs -/

/-- **Input (1).**  Every hot lane of every index carries an `allowed` role with `lag ≤ 10`. -/
def PinRoles {J : Type} {n : ℕ} (B : ℕ) (H : J → Fin n → Bool) (V : J → Fin n → Role) : Prop :=
  ∀ i l, H i l = true → allowed B (V i l) ∧ (V i l).lag ≤ 10

/-- **Input (2).**  Fallback (A): a hot near-marked (`K ≠ none`) center role
(`lag = 0`, `offset = 0`) has `B < s`; at `s = B` the center role must take the ordinary
marker. -/
def PinFallback {J : Type} {n : ℕ} (B s : ℕ) (H : J → Fin n → Bool) (V : J → Fin n → Role)
    (K : J → Fin n → Option Bool) : Prop :=
  ∀ i l, H i l = true → K i l ≠ none → (V i l).lag = 0 ∧ (V i l).offset = 0 → B < s

/-- **Input (3).**  On every win, the index's hot vector is the encode's `hotOf`, and every
encode seed lies in its lane's role pool at the round's tape. -/
def PinPools {J : Type} {n : ℕ} (k : Fin 3) (B s : ℕ) (m : Fin 9) (h35 : B ≤ 35)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (idx : Bucket n × Ticket → J) : Prop :=
  ∀ z∈Forest.Physical.CarrierBridge.wins k n B m,
    H (idx z) = hotOf B s z.1 z.2 (rolesOf k h35 z.1 z.2) ∧
    ∀ l, CarrierEncode.seedsOf B z.1 (rolesOf k h35 z.1 z.2) l ∈
      rolePool B s (CarrierEvent.turnTape z.2) (V (idx z) l) (K (idx z) l) (H (idx z) l)

/-- **Input (4), dates.**  The cut and the offered start. -/
structure PinDates (B s : ℕ) : Prop where
  h26 : B ≤ 26
  h4 : s%4=0
  hs : s ≤ 36
  hB : B ≤ s

/-! ### The close -/

/-- **The start-side carrier price with role-indexed, pin-priced pools.**  `carrier_price'`
with pools `rolePool` and center accounts at `markerPrice`, through `transfer'`,
`fits_of_event''`, `paidClose'` and `roleAccounts_allowed`.  Inputs (1)-(4) are hypotheses. -/
theorem carrier_price_pin {J : Type} [Fintype J] {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (dates : PinDates j s) (wave : WaveCap n q f)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (idx : Bucket n × Ticket → J)
    (roles : PinRoles j H V) (fallback : PinFallback j s H V K)
    (pool : PinPools k j s m (by have := dates.h26; omega) H V K idx)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by have := dates.h26; omega) m
      (Forest.Physical.CarrierBridge.price k n n (fun _ => n*64^(n+1))
        (fun i => CarrierTapePaid.rateOf' (fun t l => rolePool j s t (V i l) (K i l) (H i l))
          (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l)) (H i) s
          (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))) :=
  have h35 : j ≤ 35 := by have := dates.h26; omega
  Forest.Physical.CarrierBridge.transfer' k n j (by omega) m
    (fun i t l => rolePool j s t (V i l) (K i l) (H i l))
    (fun i z => allEvent univ s j q f (CarrierPaid.datesFrom s) (H i) z) (fun _ => n*64^(n+1))
    (fun i => CarrierTapePaid.rateOf' (fun t l => rolePool j s t (V i l) (K i l) (H i l))
      (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l)) (H i) s
      (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))
    (fun z => ⟨idx z,
      (CarrierEncode.roundOf j z.1 z.2 (rolesOf k h35 z.1 z.2),0+n*CarrierEncode.ownerCode z)⟩)
    (fun z hz => CarrierEncode.fits_of_event'' (fun i t l => rolePool j s t (V i l) (K i l) (H i l))
      (fun _ => univ) H (fun _ => j) (idx z) 0 dates.h4 dates.hs dates.hB dates.h26
      (rolesOf_first k h35 z.1 z.2) (wins_regular hz) (pool z hz).1
      (fun _ _ => domUniv (Finset.filter_subset _ _))
      (pool z hz).2 hn)
    (CarrierEncode.encode_injOn idx (fun _ => 0) (rolesOf k h35) (fun _ _ => hn))
    (fun i => paidClose' (fun i t l => rolePool j s t (V i l) (K i l) (H i l)) (fun _ => univ) H
      (fun i _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (V i l) (K i l)) (H i l))
      dates.h26 dates.h4 dates.hs wave
      (roleAccounts_allowed n s j (by omega) (by have := dates.hs; omega) dates.hB H V K roles
        fallback) g M W bound i)

/-! ### Input (1) for first-contact roles -/

/-- **(1) for a first-contact role.**  It is `allowed` (its `contact`), and its lag is at most
the lag `≤ 10` of the contact `fc_cover` provides. -/
theorem fc_allowed {k : Fin 3} {B : ℕ} {r y : Ticket} {v : Role} (cf : firstContact k B r y v)
    (h35 : B ≤ 35) : allowed B v ∧ v.lag ≤ 10 := by
  obtain ⟨w,c,l⟩ := CarrierFirst.fc_cover (k:=k) (r:=r) (y:=y) h35
  have := cf.2.1 w c
  exact ⟨cf.1.1, by omega⟩

/-! ### The key index -/

/-- A role key: a lag below `11` and an offset below `2049`.  Pools and prices read a role only
through its lag and offset. -/
abbrev RoleKey := Fin 11 × Fin 2049

/-- The role of a key at cut `B`, with bits padded to the length `allowed` requires. -/
def keyRole (B : ℕ) (p : RoleKey) : Role :=
  ⟨p.1.val, (p.2.val : ℤ), List.replicate (46 - (B + p.1.val)) false⟩

/-- The key of a role. -/
def roleKey (v : Role) : RoleKey :=
  (⟨v.lag % 11, Nat.mod_lt _ (by norm_num)⟩, ⟨v.offset.toNat % 2049, Nat.mod_lt _ (by norm_num)⟩)

/-- A hot lane's key: an `allowed` lag/offset key and the near marker's bit. -/
abbrev PinKey (B : ℕ) := {p : RoleKey // allowed B (keyRole B p)} × Bool

/-- The key index: per lane, `none` (cold) or the hot lane's key. -/
abbrev PinIndex (n B : ℕ) := Fin n → Option (PinKey B)

def pinHot {n B : ℕ} (i : PinIndex n B) (l : Fin n) : Bool := (i l).isSome

def pinRole {n B : ℕ} (i : PinIndex n B) (l : Fin n) : Role :=
  match i l with
  | some p => keyRole B p.1.val
  | none => keyRole B (0, 0)

def pinBit {n B : ℕ} (i : PinIndex n B) (l : Fin n) : Bool :=
  match i l with
  | some p => p.2
  | none => false

/-- **The marker choice (fallback (A)).**  The near marker with bit `c`, except that the center
role at `s = B` takes the ordinary marker. -/
def pinMarker (B s : ℕ) (v : Role) (c : Bool) : Option Bool :=
  if v.lag = 0 ∧ v.offset = 0 ∧ s = B then none else some c

/-- The marker of the key index. -/
def pinK {n : ℕ} (B s : ℕ) (i : PinIndex n B) (l : Fin n) : Option Bool :=
  pinMarker B s (pinRole i l) (pinBit i l)

/-- The encode's key index: a lane is hot when its seed is live at `s` (and its key is
`allowed`); it stores its role's key and its seed's own bit at `B + lag`. -/
def pinIndex {n : ℕ} (B s : ℕ) (z : Bucket n × Ticket) (vs : Fin n → Role) : PinIndex n B :=
  fun l => if h : hotOf B s z.1 z.2 vs l = true ∧ allowed B (keyRole B (roleKey (vs l))) then
    some (⟨roleKey (vs l), h.2⟩, (play (CarrierEncode.seedsOf B z.1 vs l)).dir (B + (vs l).lag))
    else none

/-! ### Inputs (1) and (2) for the key index -/

/-- **(1) for the key index**, by construction. -/
theorem pinRoles_index (n B : ℕ) : PinRoles B (pinHot (n:=n) (B:=B)) pinRole := by
  intro i l h
  simp only [pinHot, pinRole] at h ⊢
  cases e : i l with
  | none =>
    rw [e] at h
    simp at h
  | some p =>
    have := p.1.1.1.isLt
    exact ⟨p.1.2, by show p.1.1.1.val ≤ 10; omega⟩

/-- **(2) for the marker choice `pinMarker`**, for any roles and bits once `B ≤ s`. -/
theorem pinFallback_marker {J : Type} {n : ℕ} (B s : ℕ) (hBs : B ≤ s) (H : J → Fin n → Bool)
    (V : J → Fin n → Role) (c : J → Fin n → Bool) :
    PinFallback B s H V (fun i l => pinMarker B s (V i l) (c i l)) := by
  intro i l _ hK hc
  by_contra hlt
  apply hK
  show pinMarker B s (V i l) (c i l) = none
  unfold pinMarker
  rw [if_pos ⟨hc.1, hc.2, by omega⟩]

theorem pinMarker_cases (B s : ℕ) (v : Role) (c : Bool) :
    pinMarker B s v c = none ∨ pinMarker B s v c = some c := by
  unfold pinMarker
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Input (3) for the key index -/

/-- The key of an `allowed` role with `lag ≤ 10` keeps its lag and offset, and is `allowed`. -/
theorem keyRole_roleKey {B : ℕ} {v : Role} (hv : allowed B v) (lag10 : v.lag ≤ 10) :
    (keyRole B (roleKey v)).lag = v.lag ∧ (keyRole B (roleKey v)).offset = v.offset ∧
      allowed B (keyRole B (roleKey v)) := by
  have hl : (keyRole B (roleKey v)).lag = v.lag := by
    show v.lag % 11 = v.lag
    omega
  have hp := size_mono lag10
  have e : Geometry.size 10=1024 := rfl
  have ho : (keyRole B (roleKey v)).offset = v.offset := by
    show ((v.offset.toNat % 2049 : ℕ) : ℤ) = v.offset
    rcases hv.2.2 with ⟨_, h0⟩ | ⟨lo, hi⟩
    · omega
    · omega
  obtain ⟨a1, a2, a3⟩ := hv
  refine ⟨hl, ho, (show _ ∧ _ ∧ _ from ⟨?_, ?_, ?_⟩)⟩
  · rw [hl]
    exact a1
  · show B + v.lag % 11 + (List.replicate (46 - (B + v.lag % 11)) false).length = 46
    rw [List.length_replicate]
    omega
  · rw [hl, ho]
    exact a3

/-- The marker pool reads a role only through its lag and offset. -/
theorem markerPool_congr {B s : ℕ} {t : Tape} {v w : Role} (m : Option Bool)
    (hl : w.lag = v.lag) (ho : w.offset = v.offset) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPool B s t w m = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPool B s t v m := by
  obtain ⟨lv, ov, bv⟩ := v
  obtain ⟨lw, ow, bw⟩ := w
  dsimp only at hl ho
  subst hl ho
  cases m <;> rfl

/-- **A live encode seed lies in its marker pool** (`start_mem_role`, `start_mem_near`), for
any role `w` with the seed role's lag and offset and the ordinary or the seed's own near
marker. -/
theorem seed_mem_markerPool {n B s : ℕ} (b : Bucket n) (vs : Fin n → Role) (t : Tape)
    (l : Fin n) {w : Role} {m : Option Bool}
    (hl : w.lag = (vs l).lag) (ho : w.offset = (vs l).offset)
    (hh : Coins.Account.live (play (CarrierEncode.seedsOf B b vs l)) (goal B t) s = true)
    (hm : m = none ∨ m = some ((play (CarrierEncode.seedsOf B b vs l)).dir (B + (vs l).lag))) :
    CarrierEncode.seedsOf B b vs l ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPool B s t w m := by
  rw [markerPool_congr m hl ho]
  rcases hm with rfl | rfl
  · exact mem_sitePoolRole.mpr ⟨hh, start_mem_role B (CarrierEvent.turnTape (b l)) (vs l)⟩
  · exact start_mem_near B s t (CarrierEvent.turnTape (b l)) (vs l) hh

/-- The key index's hot vector is the encode's `hotOf` once every key is `allowed`. -/
theorem pinHot_index {n B s : ℕ} (z : Bucket n × Ticket) (vs : Fin n → Role)
    (hv : ∀ l, allowed B (keyRole B (roleKey (vs l)))) :
    pinHot (pinIndex B s z vs) = hotOf B s z.1 z.2 vs := by
  funext l
  simp only [pinHot, pinIndex]
  by_cases h : hotOf B s z.1 z.2 vs l = true
  · rw [dif_pos ⟨h, hv l⟩]
    exact h.symm
  · rw [dif_neg (fun c => h c.1)]
    exact (Bool.eq_false_iff.mpr h).symm

/-- **(3) for one encode round**: first-contact roles give `allowed` keys with `lag ≤ 10`
(`fc_allowed`), so the hot vector is `hotOf` and every seed lies in its lane's pool. -/
theorem pinIndex_pools {n B s : ℕ} {k : Fin 3} (h35 : B ≤ 35) (z : Bucket n × Ticket)
    (vs : Fin n → Role) (cf : ∀ l, firstContact k B z.2 (z.1 l) (vs l)) :
    pinHot (pinIndex B s z vs) = hotOf B s z.1 z.2 vs ∧
    ∀ l, CarrierEncode.seedsOf B z.1 vs l ∈
      rolePool B s (CarrierEvent.turnTape z.2) (pinRole (pinIndex B s z vs) l)
        (pinK B s (pinIndex B s z vs) l) (pinHot (pinIndex B s z vs) l) := by
  have kv := fun l => keyRole_roleKey (fc_allowed (cf l) h35).1 (fc_allowed (cf l) h35).2
  refine ⟨pinHot_index z vs fun l => (kv l).2.2, fun l => ?_⟩
  by_cases h : hotOf B s z.1 z.2 vs l = true
  · simp only [pinK, pinRole, pinHot, pinBit, pinIndex, dif_pos (And.intro h (kv l).2.2),
      Option.isSome_some]
    exact seed_mem_markerPool z.1 vs (CarrierEvent.turnTape z.2) l (kv l).1 (kv l).2.1 h
      (pinMarker_cases _ _ _ _)
  · simp only [pinK, pinRole, pinHot, pinBit, pinIndex,
      dif_neg (fun c : hotOf B s z.1 z.2 vs l = true ∧ allowed B (keyRole B (roleKey (vs l))) =>
        h c.1), Option.isSome_none]
    exact mem_sitePool.mpr (Bool.eq_false_iff.mpr h)

/-- **(3) for the key index** on every win. -/
theorem pinPools_index {n B s : ℕ} (k : Fin 3) (m : Fin 9) (h35 : B ≤ 35) :
    PinPools k B s m h35 (pinHot (n:=n) (B:=B)) pinRole (pinK B s)
      (fun z => pinIndex B s z (rolesOf k h35 z.1 z.2)) :=
  fun z _ => pinIndex_pools h35 z _ (rolesOf_first k h35 z.1 z.2)

/-- **`carrier_price_pin` on the key index**: (1), (2), (3) proved (`pinRoles_index`,
`pinFallback_marker`, `pinPools_index`); only (4) is left as hypotheses. -/
theorem carrier_price_pin_index {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (dates : PinDates j s) (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by have := dates.h26; omega) m
      (Forest.Physical.CarrierBridge.price k n n (fun _ => n*64^(n+1))
        (fun i : PinIndex n j => CarrierTapePaid.rateOf'
          (fun t l => rolePool j s t (pinRole i l) (pinK j s i l) (pinHot i l))
          (fun _ l => siteAccount j s (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierTapePaid.markerPrice j s (pinRole i l) (pinK j s i l)) (pinHot i l))
          (pinHot i) s (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))) :=
  have h35 : j ≤ 35 := by have := dates.h26; omega
  carrier_price_pin k m hn dates wave pinHot pinRole (pinK j s)
    (fun z => pinIndex j s z (rolesOf k h35 z.1 z.2)) (pinRoles_index n j)
    (pinFallback_marker j s dates.hB pinHot pinRole pinBit) (pinPools_index k m h35) g M W bound

#print axioms carrier_price_pin
#print axioms fc_allowed
#print axioms pinRoles_index
#print axioms pinFallback_marker
#print axioms keyRole_roleKey
#print axioms seed_mem_markerPool
#print axioms pinIndex_pools
#print axioms pinPools_index
#print axioms carrier_price_pin_index
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
