import Uniform2754HighLoadCarrierPin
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

/-! ### Role-indexed start accounts

Wires the role-pinned pools of `Uniform2754HighLoadCarrierPin.lean` into the `Accounts'` bundle
of `Uniform2754HighLoadCarrierTapePaid.lean`, in parallel with `siteAccounts` there.

Each lane carries a role `v` and a marker `m : Option Bool`:

* `m = none` — the **ordinary marker**: a hot lane's pool is `sitePoolRole B s t v`, priced with
  `2^46 * siteRate (s - (B + v.lag))`;
* `m = some c` — the **near marker** with next bit `c`: a hot lane's pool is
  `sitePoolNear B s t v c`, priced with `2^46 * siteRate (s - (B + v.lag + 1))`.

Cold lanes keep `sitePool B s t false` and a fresh account.

The date hypothesis of the pins (`B + lag ≤ s`, or `+ 1` for the near marker) is taken from the
named side condition `LiveContactBeforeS`: every seed that is live at `s` and has the marker's
contact also has the marker date `≤ s`.  It is proved below for `allowed` roles with
`lag ≤ 10` and `B ≤ s` (`liveContactBeforeS_none`, `liveContactBeforeS_some`), except for a
near-marked center role at `s = B`.  It fails in general for `lag ≥ 11`: the seed at
`siteAt 0` at date `B` with bits `1,0,…,0` is live at `s = B` and reaches offset `1024` at
`B + 11`. -/

namespace Coins.Account.CarrierTapePaid
open Rolling Colors CarrierPaid CarrierRolled CarrierAccept CarrierSupply CarrierClose
  Wide.Repair.Hybrid
variable {n : ℕ}

/-! ### Markers: pool, date, site and price -/

/-- The pool of a hot lane with role `v` and marker `m`. -/
def markerPool (B s : ℕ) (t : Tape) (v : Role) : Option Bool → Finset Seed
  | none => sitePoolRole B s t v
  | some c => sitePoolNear B s t v c

/-- The date from which the marker credits. -/
def markerDate (B : ℕ) (v : Role) : Option Bool → ℕ
  | none => B + v.lag
  | some _ => B + v.lag + 1

/-- The site every member of the marker's pool shares at `markerDate`. -/
def markerSite (v : Role) : Option Bool → Site
  | none => siteAt v.offset
  | some c => step (siteAt v.offset) c

/-- The marker's center price. -/
def markerPrice (B s : ℕ) (v : Role) (m : Option Bool) : ℚ :=
  2^46 * Reentry.Partial.siteRate (s - markerDate B v m)

/-- The pool of a lane: the marker pool when hot, the cold site pool otherwise. -/
def rolePool (B s : ℕ) (t : Tape) (v : Role) (m : Option Bool) : Bool → Finset Seed
  | true => markerPool B s t v m
  | false => sitePool B s t false

/-! ### The side condition -/

/-- **Side condition.**  A seed that is live at the offered start `s`
against `goal B t` and has the marker's contact (the role's site at `B + v.lag`, and for the
near marker also the bit `c` on the next step) has the marker date `≤ s`:
`B + v.lag ≤ s` for the ordinary marker, `B + v.lag + 1 ≤ s` for the near marker. -/
def LiveContactBeforeS (B s : ℕ) (v : Role) : Option Bool → Prop
  | none => ∀ (t : Tape) (x : Seed), Coins.Account.live (play x) (goal B t) s = true →
      (play x).site (B + v.lag) = siteAt v.offset → B + v.lag ≤ s
  | some c => ∀ (t : Tape) (x : Seed), Coins.Account.live (play x) (goal B t) s = true →
      (play x).site (B + v.lag) = siteAt v.offset → (play x).dir (B + v.lag) = c →
      B + v.lag + 1 ≤ s

/-- The side condition holds whenever the marker date is already `≤ s`. -/
theorem liveContactBeforeS_of_date {B s : ℕ} {v : Role} {m : Option Bool}
    (h : markerDate B v m ≤ s) : LiveContactBeforeS B s v m := by
  cases m with
  | none => exact fun _ _ _ _ => h
  | some c => exact fun _ _ _ _ _ => h

/-! ### The side condition for `allowed` roles with `lag ≤ 10`

The goal `goal B t` sits at `siteAt 0` at date `B`.  The step `x ↦ 2x + b (mod 2049)` keeps a
site below `2^j` after `j ≤ 11` steps from `0`, without wrapping.  A seed live at `s` with
`B ≤ s ≤ B + lag` therefore sits below `2^lag ≤ 1024` at `B + lag`, so it cannot be at an
alias offset `1024 ≤ offset ≤ 1024 + 2^lag (≤ 2048)`.  The only roles left are the center
roles (`lag = 0`, `offset = 0`), whose ordinary date `B` is `≤ s`; the near marker still needs
`B < s` for them. -/

/-- From a site below `2^j`, `m` more steps stay below `2^(j+m)` while `j + m ≤ 11`. -/
theorem siteBound (p : Contacts.Path) {d j : ℕ} (h : (p.site d).val < 2^j) :
    ∀ m, j + m ≤ 11 → (p.site (d+m)).val < 2^(j+m) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hi := ih (by omega)
    have hp : 2^(j+m) ≤ 1024 := by
      calc 2^(j+m) ≤ 2^10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 1024 := by norm_num
    rw [show d + (m+1) = (d+m) + 1 by omega, p.follows]
    show (2 * (p.site (d+m)).val + (p.dir (d+m)).toNat) % 2049 < 2^(j+(m+1))
    have hb : (p.dir (d+m)).toNat ≤ 1 := Bool.toNat_le _
    rw [Nat.mod_eq_of_lt (by omega), show j + (m+1) = (j+m) + 1 by omega, pow_succ]
    omega

theorem goal_site_B (B : ℕ) (t : Tape) : ((goal B t).site B).val = 0 := by
  have e : (goal B t).site B = siteAt 0 := Coins.right t B (siteAt 0)
  rw [e]
  rfl

/-- **No live alias contact at or after `s`.** -/
theorem alias_not_live {B s : ℕ} {t : Tape} {v : Role} {x : Seed} (hBs : B ≤ s)
    (hsl : s ≤ B + v.lag) (lag10 : v.lag ≤ 10) (lo : 1024 ≤ v.offset)
    (hi : v.offset ≤ 1024 + Geometry.size v.lag)
    (hl : Coins.Account.live (play x) (goal B t) s = true)
    (hr : (play x).site (B + v.lag) = siteAt v.offset) : False := by
  have g := siteBound (goal B t) (d := B) (j := 0) (by rw [goal_site_B]; norm_num) (s - B)
    (by omega)
  rw [show B + (s - B) = s by omega, ← (live_iff _ _ _).mp hl] at g
  have l := siteBound (play x) (d := s) (j := 0 + (s - B)) g (B + v.lag - s) (by omega)
  rw [show s + (B + v.lag - s) = B + v.lag by omega, hr,
    show 0 + (s - B) + (B + v.lag - s) = v.lag by omega] at l
  have hp : 2^v.lag ≤ 1024 := by
    calc 2^v.lag ≤ 2^10 := Nat.pow_le_pow_right (by norm_num) lag10
      _ = 1024 := by norm_num
  have hz : Geometry.size v.lag = ((2^v.lag : ℕ) : ℤ) := by
    unfold Geometry.size
    push_cast
    rfl
  change (v.offset % 2049).toNat < 2^v.lag at l
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at l
  omega

/-- **The ordinary side condition holds** for every `allowed` role with `lag ≤ 10` once
`B ≤ s`. -/
theorem liveContactBeforeS_none {B s : ℕ} {v : Role} (hBs : B ≤ s) (hv : allowed B v)
    (lag10 : v.lag ≤ 10) : LiveContactBeforeS B s v none := by
  intro t x hl hr
  by_contra hlt
  rcases hv.2.2 with ⟨h0, _⟩ | ⟨lo, hi⟩
  · omega
  · exact alias_not_live hBs (by omega) lag10 lo hi hl hr

/-- **The near side condition holds** for every `allowed` role with `lag ≤ 10` once `B ≤ s`,
except that a center role (`lag = 0`, `offset = 0`) also needs `B < s`. -/
theorem liveContactBeforeS_some {B s : ℕ} {v : Role} (c : Bool) (hBs : B ≤ s)
    (hv : allowed B v) (lag10 : v.lag ≤ 10) (center : v.lag = 0 ∧ v.offset = 0 → B < s) :
    LiveContactBeforeS B s v (some c) := by
  intro t x hl hr _
  by_contra hlt
  rcases hv.2.2 with ⟨h0, h1⟩ | ⟨lo, hi⟩
  · have := center ⟨h0, h1⟩
    omega
  · exact alias_not_live hBs (by omega) lag10 lo hi hl hr

/-- The side condition for one lane from `allowed`, `lag ≤ 10`, `B ≤ s`, and `B < s` for a
near-marked center role. -/
theorem liveContactBeforeS_allowed {B s : ℕ} {v : Role} {m : Option Bool} (hBs : B ≤ s)
    (hv : allowed B v) (lag10 : v.lag ≤ 10)
    (center : m ≠ none → v.lag = 0 ∧ v.offset = 0 → B < s) : LiveContactBeforeS B s v m := by
  cases m with
  | none => exact liveContactBeforeS_none hBs hv lag10
  | some c => exact liveContactBeforeS_some c hBs hv lag10 (center (by simp))

theorem mem_markerPool_live {B s : ℕ} {t : Tape} {v : Role} {m : Option Bool} {x : Seed}
    (hx : x ∈ markerPool B s t v m) : Coins.Account.live (play x) (goal B t) s = true := by
  cases m with
  | none => exact (mem_sitePoolRole.mp hx).1
  | some c => exact (mem_sitePoolRole.mp (mem_sitePoolNear.mp hx).1).1

theorem mem_markerPool_site {B s : ℕ} {t : Tape} {v : Role} {m : Option Bool} {x : Seed}
    (hx : x ∈ markerPool B s t v m) : (play x).site (markerDate B v m) = markerSite v m := by
  cases m with
  | none => exact (mem_sitePoolRole.mp hx).2
  | some c => exact sitePoolNear_site hx

/-- **The date hypothesis from the side condition**, for any member of the marker pool. -/
theorem markerDate_le {B s : ℕ} {t : Tape} {v : Role} {m : Option Bool} {x : Seed}
    (hL : LiveContactBeforeS B s v m) (hx : x ∈ markerPool B s t v m) :
    markerDate B v m ≤ s := by
  cases m with
  | none =>
    obtain ⟨hl, hr⟩ := mem_sitePoolRole.mp hx
    exact hL t x hl hr
  | some c =>
    obtain ⟨hr, hc⟩ := mem_sitePoolNear.mp hx
    obtain ⟨hl, hs⟩ := mem_sitePoolRole.mp hr
    exact hL t x hl hs hc

/-! ### Pool obligations -/

/-- **`ok`** for a marker pool: rotating a seed's end bits keeps its sites at dates `≤ 44` and
its bits at dates `< 44` (`sameSeed`); the marker date is `≤ s ≤ 44` by the side condition. -/
theorem markerPool_stable {B s : ℕ} (hs : s ≤ 44) (t : Tape) {v : Role} {m : Option Bool}
    (hL : LiveContactBeforeS B s v m) : Coins.stable (markerPool B s t v m) := by
  intro x hx b
  have hd := markerDate_le hL hx
  have e := Coins.sameSeed x b
  have hlive : Coins.Account.live (play (Coins.rotate x b)) (goal B t) s = true :=
    (live_congr (e.1 s hs) rfl).trans (mem_markerPool_live hx)
  cases m with
  | none =>
    have hd' : B + v.lag ≤ 44 := le_trans hd hs
    exact mem_sitePoolRole.mpr ⟨hlive, (e.1 _ hd').trans (mem_sitePoolRole.mp hx).2⟩
  | some c =>
    have hd' : B + v.lag + 1 ≤ 44 := le_trans hd hs
    obtain ⟨hr, hc⟩ := mem_sitePoolNear.mp hx
    exact mem_sitePoolNear.mpr ⟨mem_sitePoolRole.mpr ⟨hlive,
      (e.1 _ (by omega)).trans (mem_sitePoolRole.mp hr).2⟩, (e.2 _ (by omega)).trans hc⟩

/-- **`inv`** for the role pool: the tape shift only moves the goal, whose site at `s ≤ 44` is
unchanged (`sameGoal`, needs `B ≤ 44`). -/
theorem sitePoolRole_inv {B s : ℕ} (hB : B ≤ 44) (hs : s ≤ 44) (b : Bonus n) (t : Tape)
    (v : Role) : sitePoolRole B s (Coins.shift b t) v = sitePoolRole B s t v := by
  have e : (goal B (Coins.shift b t)).site s = (goal B t).site s :=
    (Coins.sameGoal (B := B) t (Coins.fstBits b.1) hB).1 s hs
  ext x
  rw [mem_sitePoolRole, mem_sitePoolRole, live_congr (a := play x) (a' := play x) rfl e]

theorem markerPool_inv {B s : ℕ} (hB : B ≤ 44) (hs : s ≤ 44) (b : Bonus n) (t : Tape)
    (v : Role) (m : Option Bool) : markerPool B s (Coins.shift b t) v m = markerPool B s t v m := by
  cases m with
  | none => exact sitePoolRole_inv hB hs b t v
  | some c =>
    ext x
    show x ∈ sitePoolNear B s (Coins.shift b t) v c ↔ x ∈ sitePoolNear B s t v c
    rw [mem_sitePoolNear, mem_sitePoolNear, sitePoolRole_inv hB hs b t v]

/-- **The marker pin**: `sitePoolRole_pinSparse` or `sitePoolNear_pinSparse`. -/
theorem markerPool_pinSparse {B s : ℕ} (t : Tape) (v : Role) (m : Option Bool)
    (h : markerDate B v m ≤ s) (hs : s ≤ 44) :
    Sparse play blank (markerPool B s t v m) s (markerPrice B s v m) := by
  cases m with
  | none => exact sitePoolRole_pinSparse B s t v h hs
  | some c => exact sitePoolNear_pinSparse B s t v c h hs

theorem markerPrice_nonneg (B s : ℕ) (v : Role) (m : Option Bool) : 0 ≤ markerPrice B s v m := by
  unfold markerPrice Reentry.Partial.siteRate
  positivity

/-- **The marker pool is sparse at `s`** under the side condition: a nonempty pool gives the
date through `markerDate_le`, an empty one is sparse at any nonnegative price. -/
theorem markerPool_sparse {B s : ℕ} (hs : s ≤ 44) (t : Tape) {v : Role} {m : Option Bool}
    (hL : LiveContactBeforeS B s v m) :
    Sparse play blank (markerPool B s t v m) s (markerPrice B s v m) := by
  by_cases ne : (markerPool B s t v m).Nonempty
  · obtain ⟨x, hx⟩ := ne
    exact markerPool_pinSparse t v m (markerDate_le hL hx) hs
  · rw [Finset.not_nonempty_iff_eq_empty] at ne
    intro T sub _
    rw [ne, Finset.subset_empty] at sub
    subst sub
    simpa using markerPrice_nonneg B s v m

/-! ### The bundle -/

/-- **The role-indexed start accounts discharge `Accounts'`.**  Hot lane `l` of shape `i` has
role `V i l` and marker `K i l`; its pool is the marker pool and its account a center account
priced at `markerPrice`.  Cold lanes keep `sitePool B s t false` and a fresh account.  The only
external input is the side condition `LiveContactBeforeS` on the hot lanes. -/
theorem roleAccounts {J : Type} (n s B : ℕ) (hB : B ≤ 44) (hs : s ≤ 44)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (liveBefore : ∀ i l, H i l = true → LiveContactBeforeS B s (V i l) (K i l)) :
    Accounts' n s B (fun i t l => rolePool B s t (V i l) (K i l) (H i l)) H
      (fun i _ l => siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)) where
  ok := by
    intro i t l
    show Coins.stable (rolePool B s t (V i l) (K i l) (H i l))
    cases he : H i l with
    | true => exact markerPool_stable hs t (liveBefore i l he)
    | false => exact sitePool_stable B hs t false
  inv := by
    intro i b t
    funext l
    show rolePool B s (Coins.shift b t) (V i l) (K i l) (H i l) = rolePool B s t (V i l) (K i l) (H i l)
    cases H i l with
    | true => exact markerPool_inv hB hs b t (V i l) (K i l)
    | false => exact sitePool_inv B hB hs b t false
  hot := fun i _ l => siteAccount_hot B s _ (H i l)
  initial := by
    intro i t l U sub
    have sub' : U ⊆ rolePool B s t (V i l) (K i l) (H i l) := sub
    cases he : H i l with
    | true =>
      rw [he] at sub'
      have sub'' : U ⊆ markerPool B s t (V i l) (K i l) := sub'
      simp only [siteAccount, if_true]
      refine ⟨sparseMono play (markerPool_sparse hs t (liveBefore i l he)) sub'' le_rfl,
        fun x hx => ?_⟩
      exact (live_iff (play x) (goal B t) s).mp (mem_markerPool_live (sub'' hx))
    | false =>
      simp only [siteAccount]
      trivial

/-- `roleAccounts` from the bare dates `B + lag ≤ s` (ordinary) and `B + lag + 1 ≤ s` (near). -/
theorem roleAccounts_of_dates {J : Type} (n s B : ℕ) (hB : B ≤ 44) (hs : s ≤ 44)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (date : ∀ i l, H i l = true → markerDate B (V i l) (K i l) ≤ s) :
    Accounts' n s B (fun i t l => rolePool B s t (V i l) (K i l) (H i l)) H
      (fun i _ l => siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)) :=
  roleAccounts n s B hB hs H V K fun i l he => liveContactBeforeS_of_date (date i l he)

/-- **`roleAccounts` with the side condition proved**: every hot lane's role is `allowed` with
`lag ≤ 10`, `B ≤ s`, and a near-marked center role has `B < s`. -/
theorem roleAccounts_allowed {J : Type} (n s B : ℕ) (hB : B ≤ 44) (hs : s ≤ 44) (hBs : B ≤ s)
    (H : J → Fin n → Bool) (V : J → Fin n → Role) (K : J → Fin n → Option Bool)
    (hv : ∀ i l, H i l = true → allowed B (V i l) ∧ (V i l).lag ≤ 10)
    (center : ∀ i l, H i l = true → K i l ≠ none → (V i l).lag = 0 ∧ (V i l).offset = 0 →
      B < s) :
    Accounts' n s B (fun i t l => rolePool B s t (V i l) (K i l) (H i l)) H
      (fun i _ l => siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)) :=
  roleAccounts n s B hB hs H V K fun i l he =>
    liveContactBeforeS_allowed hBs (hv i l he).1 (hv i l he).2 (center i l he)

/-- `paidClose'` on the role-indexed bundle. -/
theorem rolePaidClose {n : ℕ} {J : Type} {s q f B : ℕ}
    (D : J → Finset (Teams n)) (H : J → Fin n → Bool) (V : J → Fin n → Role)
    (K : J → Fin n → Option Bool)
    (hB : B ≤ 26) (h4 : s%4=0) (hs : s ≤ 36) (wave : WaveCap n q f)
    (liveBefore : ∀ i l, H i l = true → LiveContactBeforeS B s (V i l) (K i l))
    (g : ℕ) (M : Policies) (W : ℕ → Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s,BinBound (n:=n) g q f d M (W d)) (i : J) :
    wholeMean' (fun t l => rolePool B s t (V i l) (K i l) (H i l))
        (fun z => Contacts.Masks.ind (allEvent (D i) s B q f (datesFrom s) (H i) z)) ≤
      rateOf' (fun t l => rolePool B s t (V i l) (K i l) (H i l))
        (fun _ l => siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)) (H i) s
        (rolled fun d => (binTable n (W d)).step d) :=
  paidClose' (fun i t l => rolePool B s t (V i l) (K i l) (H i l)) D H
    (fun i _ l => siteAccount B s (markerPrice B s (V i l) (K i l)) (H i l)) hB h4 hs wave
    (roleAccounts n s B (by omega) (by omega) H V K liveBefore) g M W bound i

#print axioms alias_not_live
#print axioms liveContactBeforeS_none
#print axioms liveContactBeforeS_some
#print axioms roleAccounts_allowed
#print axioms markerPool_stable
#print axioms markerPool_inv
#print axioms markerPool_sparse
#print axioms roleAccounts
#print axioms roleAccounts_of_dates
#print axioms rolePaidClose

end Coins.Account.CarrierTapePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
