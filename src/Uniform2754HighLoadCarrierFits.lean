import Uniform2754ChainRepairPhysicalDraw
import Uniform2754ChainRepairPhysicalTransfer
import Uniform2754ChainRepairFinish
import Uniform2754ChainRepairRewind
import Uniform2754HighLoadCarrierPaid
import Uniform2754ChainRepairWindow36
import Uniform2753CarrierBridge
/-
  `fits` for `CarrierBridge.transfer` — date-wise `offered`, plus the reductions of the
  `ends` conjunct and of `one` to the single encode identification.

  Target (Uniform2753CarrierBridge.lean:57-64), instantiation p := n, J := shapes,
  copies i := n, P i := allEvent (D i) s (B i) q f (datesFrom s) (H i),
  rate i := rateOf (S i) (C i) (H i) s (rolled L):

    fits : ∀ z ∈ wins k n j m, encode z ∈ entries S P copies
    one  : Set.InjOn encode (wins k n j m)

  with encode z = ⟨i,(rnd,c)⟩ ∈ entries requiring c < n, rnd.2.2 ∈ piFinset (S i), and
  allEvent (D i) … rnd = ∃ team ∈ D i, qualifies s (B i) q f (datesFrom s)
     team.all team.live (H i) rnd.1 rnd.2.1 rnd.2.2, and
  qualifies = offered … ∧ (H i = live) ∧ (K = live@36) ∧ ends (goal (B i) t) ….

  ===========================================================================================
  MOCK-CHECKED (hlfits/MockFits.lean, Mathlib-only, -j1: 5.0-6.8 s, peak 1.71 GiB).  Every proof
  body in this file is byte-identical to the mock's.  Statement-level differences are listed
  in the mock header ((a) rank words abstract, (b) opaque stubs, (c) `travel` re-proved,
  (d) the five repository lemmas of §5 enter the mock as named hypotheses, (e) binders).
  The real-import build is run on the shared host (see BUILD below).
  ===========================================================================================

  PATH ALIGNMENT (§5).  The `Pairing` datum that `finishRows` needs per lane is now supplied
  by existing lemmas, with the B-restriction and both `exposes` conditions as named
  hypotheses (`cut`/`depth`+`land`, `ca`, `ta`):
    `pairing_late`  = `pairing`  (RepairLate:28), B∈{28,32}, needs `viable`+`Timing.chosen`;
    `pairing_36`    = `pair36`   (Window36:252),  B=36, needs `contact`;
    `pairing_early` = `followsRole`/`followsTarget` (Pulse:52,57) assembled as in
                      RepairLate:65-66, any B≤ 36 with B+lag≤ 36, needs `contact`;
    `ends_of_late` / `ends_of_36` / `ends_of_early` feed these into `finishRows`
    (Finish:34) for seeds `xs j=(start B (r.2 j) (vs j),r.2 j)` and goal `goal B r.1`.
  `lane_copies`/`goal_copies` give the window alignment (`siteSame`+`turnSame` as
  `copies`) for any B on `[B+lag,46)` / `[B,46)`.

  TRANSPORT OF `Valid` (§6, mock-checked).  `normal z B t` is one translation of `Site` per
  date, shared by all lanes and the goal (same `z`, `B`), commuting with `step` for `B≤ t`.
  `valid_copies`: full alignment on `[t,46)` ⇒ carrier `Valid` ↔ physical `Valid`.
  `validOn_copies`/`carrier_valid`/`offered_of_physical`: lane `h` aligned only on
  `[L h,46)` (`L h=B+(vs h).lag`), goal on `[s,46)`, `B≤ s` ⇒ `offered` at `s..35` (unchanged)
  from `ValidOn` at each offered date: the physical test with each lane used at date `τ` only
  if `L h≤ τ`.  `validOn_of_valid` discharges it at dates `t≥ max L`.  `offered_of_window`
  needs `Valid` only on `[s,36)` (not `t< 44`).

  FIRST CONTACT (§7, mock-checked): `validOn_of_first` proves `ValidOn` from the physical
  `Valid` when each lane's role is its first contact (`firstContact`; existence `fc_exists`).
  `offered_of_first`: `offered` at `s..35` from the physical `Valid` at `s..35` with only
  `cf` (first-contact roles), `ca` for every lane, `ta`, `B≤ s`, `B≤ 35` as hypotheses.

  ENCODE ROUND (§9, mock-checked): `ends_of_pinned` closes `ends` (all six inputs derived);
  `fits_of_event` gives `encode z ∈ entries …` with hypotheses `key`, `dom`, `hot`, `pool`,
  `hc`; `encode_injOn` gives `one` given that index+copy determine the route owners.

  RANK IDENTIFICATION AND TAPES (§8, mock-checked): `reg_of_regular` (definitional, draw
  ranks = physical ranks), `exposes_turn` (carrier tapes = ticket turn tapes), and
  `offered_of_event`: `offered` from `Event.regular k b xt` with only `B≤ s`, `B≤ 35` and the
  first-contact role choice `cf` (existence: `fc_exists`) as hypotheses.  Also: `rows`/`m`/`pick`/`late`/`lanes`/`hK` of
  `ends_of_*` and `retr` of `injOn_of_leftInverse`.

  DECISION ON `one` — DONE (primary, relay 20261217T082125Z; implemented 20261217).  The
  round cannot recover the route owners (`normal` forgets the frame and `Event.path` reads
  `owner % width`), so the owner class is folded into the copy index: copies i := n·64^(n+1).
  Concretely the copy coordinate is `cBase + n·ownerCode (b,xt)` with the lane copy
  `cBase < n` and `ownerCode (b,x) := (finFunctionFinEquiv (owners (b,x))).val < 64^(n+1)`
  the owner tuple `owners (b,x) = Fin.cons x.1.1 (fun j => (b j).1.1) : Fin (n+1) → Fin 64`.
  * `encode_injOn` (= `one`) is now PROVED OUTRIGHT: the `own` hypothesis is gone; the copy
    coordinate recovers `ownerCode` as its base-`n` quotient (`cBase < n`), `ownerCode` is
    injective (`finFunctionFinEquiv`), and that owner equality is exactly what `round_inj`
    (with `turnTape_inj`) consumes.
  * `fits_of_event` re-proved: the new copy `cBase + n·ownerCode (b,xt) < n·64^(n+1)` (from
    `cBase < n` and `ownerCode_lt`), i.e. `c < copies i` for `copies i := n·64^(n+1)`.
  * §10 `Forest.Physical.CarrierBridge` PROVED, in two parts that never write a fresh
    `card Tape` (Tape has no `Fintype` instance at this scope in the real closure):
      price_cancel : price k n n (fun _ => n·64^(n+1)) rate = 64^(n+1) · price k n n (fun _ => n) rate
      owner_card   : card Ticket · card (Bucket n) = 64^(n+1) · (2^46·255^15)^(n+1).
    So the copies factor 64^(n+1) cancels against the owner factor of the denominator,
    normalizing the per-shape price against the owner-free space (2^46·255^15)^(n+1).  Owner-independence of `rate i` is NOT
    needed as a hypothesis: `copies` is the constant `n·64^(n+1)` and the round `roundOf`
    carries no owner (no `·.1.1`), so `price` is literally 64^(n+1)· the old per-shape price.
  All three mock-checked (hlfits/MockFits.lean, Mathlib-only): axioms exactly
  [propext, Classical.choice, Quot.sound], no sorry/native_decide.

  NAME-CLASH FIX (§5-§9, relay 20261217; parked by lead after landing).  In the real closure
  the Fits-local uses of `normal`/`Joined`/`size` resolved wrongly: enclosing
  `…AnyCut.Coins.normal` (ChainRepairPlain) shadows the Site-valued `…AnyCut.normal`
  (OrbitFirstRoleSilence); `Joined` is ambiguous `_root_.Joined` (Mathlib) vs `Contacts.Joined`;
  `size` is ambiguous `PhysicalRanks.size` vs `Geometry.size`.  Fixed by qualifying every
  Fits-local occurrence to `AnyCut.normal` / `Contacts.Joined` / `Geometry.size` (bodies kept
  byte-identical to the mock, which reproduces the collisions via the same nesting + `Coins`
  shadows and provides the qualified names as `export` aliases of its single constants).

  RANK IDENTIFICATION, proved: `rank_ident` (by `rfl`) gives stripDigits of the carrier
  words = Event.digits ∘ b and Paths.ordinary of the goal word = Event.digits x, for the
  encode draw v = (x.2, fun j => (b j).2), at every date.

  FITS INPUTS PER LANE (item 4):
    `cf`: PROVED by `fc_roles` (from `fc_exists`, since B = t ≤ 26 ≤ 35).
    `ca`/`ta`: discharged inside `offered_of_event` by `exposes_turn`; not residual.
    `h4`, `hs`, `hB` (B ≤ s via B = t), `h26`: arithmetic of the first deeper failure t and
      the offered start s; supplied by the round set-up.
    `hcn`, `hot`, `dom`, `pool`: instantiation choices of the counting side (lane copy, hot
      vector, team domain, seed domain), satisfied by construction.
    `key`: OPEN.  `live a w 36 := (Reentry.slot a w 36 0).central` is a slot predicate, while
      `central` at 36 filters by site equality.  Needed: (a) the bridge lemma
      live a w 36 = true ↔ (play a).site 36 = w.site 36 from the slot layer, and (b) that the
      anchor team Plan.selected36 equals the date-36 site-matching set.

  BUILD.  Every body above is mock-checked.  The real-import build needs the
  Uniform2753CarrierBridge closure, which contains the 36 ChainRepairRow modules that exceed
  20 GiB on x86-64; the real check is run on the shared 128 GiB host.  This file's own branch
  base does not contain CarrierBridge (commit 2df4ccfab); check it out on a tip that does.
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

namespace Coins.Account.CarrierFits
open Paired PhysicalRanks Paths CarrierPaid

variable {n : ℕ} (R : Ranks (Fin n)) (a : Fin n → Contacts.Path) (w : Contacts.Path)
variable (q f : ℕ)

/-! ## 1. Date-wise `offered` (proved; byte-identical to MockFits) -/

/-- `Contacts.Valid (paths a) w u v t = Joined (paths a) (45-t) (t+1) (Sibling w t) ∨
GoodSend …`; carrier `covered w a R t` unfolds (PairRequire.lean:36) to
`Direct (paths a) w (stripDigits R.1) (ordinary R.2) t = Visited … ∨ GoodSend …`.  So a
carrier `Valid` with the matching rank words remaps to the `offered` disjunct. -/
theorem valid_to_disjunct {t : ℕ}
    (hv : Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t) :
    Contacts.Joined (paths a) (45-t) (t+1) (Sibling w t) ∨ covered w a R t := by
  rcases hv with hj | hg
  · exact Or.inl hj
  · exact Or.inr (Or.inr hg)

/-- Every date `b+d.val` for `b ∈ datesFrom s`, `d : Fin 4` lies in `[s,36) ⊆ [0,44)`
(`datesFromMem`), so the per-date carrier `Valid` — the transport of `Event.regular.1`
across the identification above — supplies the whole `offered`. -/
theorem offered_of_valid {s : ℕ} (h4 : s%4=0) (hs : s≤ 36)
    (valid : ∀ t, t < 44 →
      Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t) :
    offered (datesFrom s) q f R a w := by
  intro b hb d
  have hd := datesFromMem h4 hs hb
  have hlt : b + d.val < 44 := by have := d.isLt; omega
  exact valid_to_disjunct (hv := valid _ hlt)

/-- `offered` needs the carrier `Valid` only at the offered dates `[s,36)` (the dates
`b+d`, `b∈datesFrom s`), not at every `t< 44`. -/
theorem offered_of_window {s : ℕ} (h4 : s%4=0) (hs : s≤ 36)
    (valid : ∀ t, s ≤ t → t < 36 →
      Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t) :
    offered (datesFrom s) q f R a w := by
  intro b hb d
  have hd := datesFromMem h4 hs hb
  have hlt : b + d.val < 36 := by have := d.isLt; omega
  exact valid_to_disjunct (hv := valid _ (by omega) hlt)

/-! ## 2. The encode round and the carrier `Valid` hypothesis, reduced

`offered_of_valid` consumes exactly
  `valid : ∀ t< 44, Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t`.
For the physical win `(b,x)` the encode round sets, per lane `i`,
  `a i := Event.path k (b i)`      (so `paths a = Event.tapes k b`),
  `w   := Event.path k x`,
  `R   := symbols rnd.1` reproducing `(Event.digits ∘ b, Event.digits x)` through
          `splitRanks` (PhysicalTransfer.lean:24; `stripDigits (symbols v).1 i = Event.digits
          (…) `, `Paths.ordinary (symbols v).2 = Event.digits x`),
and the carrier seeds via `play`/`through` with the reversed turn-tape of each ticket.

Under those choices `Contacts.Valid (paths a) w … t` is DEFINITIONALLY
`Event.valid k b x t`, which `Event.regular.1` supplies for every `t < 44`.  The content
left open is only the two equalities `paths (play ∘ rnd.2.2) = Event.tapes k b` and
`goal (B i) rnd.2.1 = Event.path k x`; by `Coins.siteSame`/`turnSame` these hold on the
window `[B+lag,46)` up to `normal`, so what remains is: pick the `Role`/`Tape`, discharge
`tracks`+`exposes`, and check `normal` acts trivially on the `Sibling`/`Joined`/`GoodSend`
data at the offered dates. -/

/-- The reduction, as an explicit hypothesis feeding `offered_of_valid`.  (Stated, not
proved: it is the encode identification above.  No `sorry`.) -/
theorem offered_of_regular {s : ℕ} (h4 : s%4=0) (hs : s≤ 36)
    (ident : ∀ t, t < 44 →
      Contacts.Valid (paths a) w (stripDigits R.1) (Paths.ordinary R.2) t) :
    offered (datesFrom s) q f R a w := by
  apply offered_of_valid <;> assumption

/-! ## 3. The `ends` conjunct, reduced to `finishRows`

`ends w v T K x = K = central (play∘x) w 36 T ∧ ∃ l f, Finish w (play∘x) v T l f`
(RepairCross.lean:35).  `RepairFinish.finishRows` delivers `Finish w a v T l f` from
  * `exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l`
    — the layout/markers of the physical complete cover (`selected`, via `firstDeparture_all`
      / `nearMarkerAll`, Law.lean:263,316 giving the near markers and `T`),
  * a terminal-supply condition `Masks.supplies (Event.terminal k (b (f d))) … d`,
  * `pick : T = univ.filter (Plan.selected36 k x b l f)`,
  * `B ≤ 36`, `sameLate (B/4) …`,
  * per `j∈T`: `sameLate (B/4) (b j).2 (v.2 j)` and
    `∃ s, Pairing B ((Event.path k x).site B) (Event.path k (b j)) (Event.path k x) (a j) w s`.
The last datum is the SAME identification as §2 (per-lane, structured).  So `ends` is
`finishRows` once that `Pairing` and the physical `exactRows` are in hand. -/

/-- `ends` reduced to its `finishRows` inputs (stated as hypotheses; no `sorry`). -/
theorem ends_of_finish {v : DrawRanks n} {T K : Finset (Fin n)} {x : Fin n → Seed}
    (hK : K = central (play ∘ x) w 36 T)
    (hF : ∃ l f, Finish w (play ∘ x) v T l f) :
    ends w v T K x :=
  ⟨hK, hF⟩

/-! ## 4. `one` via a left inverse

`encode` is injective on `wins` because the round records the physical data reversibly:
`rnd.1 = symbols⁻¹` of the two tickets' ranks (`splitRanks` is an `Equiv`, PathRanks.lean:32)
and the seeds' tapes are the tickets' turn-streams (`through`/`motion` is a bijection in the
start site, `Coins.travel`, Rewind.lean:29).  A retraction `decode : Round n → Bucket n ×
Ticket` with `decode (encode z) = z` on `wins` gives `InjOn` immediately. -/

/-- `InjOn` from any left inverse of `encode` on the win set (stated; the left inverse is
the encode identification read backwards). -/
theorem injOn_of_leftInverse {J : Type} {W : Set (Bucket n × Ticket)}
    (encode : Bucket n × Ticket → J) (decode : J → Bucket n × Ticket)
    (retr : ∀ z ∈ W, decode (encode z) = z) :
    Set.InjOn encode W := by
  intro z hz z' hz' e
  rw [← retr z hz, ← retr z' hz', e]

#print axioms valid_to_disjunct
#print axioms offered_of_valid
#print axioms offered_of_window
#print axioms ends_of_finish
#print axioms injOn_of_leftInverse

end Coins.Account.CarrierFits

/-! ## 5. Path alignment from the repository `contact`/`tracks`/`pairing` lemmas

The `Pairing` hypothesis of §3 is discharged here by calls to existing lemmas:
`followsRole`/`followsTarget` (Pulse:52,57; = `siteSame`+`turnSame`), `pairing`
(RepairLate:28), `pair36` (Window36:252) and `finishRows` (Finish:34).  The conditions
those lemmas need stay explicit, under these names, in every statement:
  * the restriction on `B`: `cut : B=28 ∨ B=32` (`pairing`), `B=36` (`pair36`), or
    `depth : B≤ 36` together with `land : B+v.lag≤ 36` (`pairing_early`);
  * the two `exposes` conditions: `ca` (lane tape `r.2 i` exposes `v.bits`) and
    `ta` (target tape `r.1` exposes `readBits x B (46-B)`);
  * `fit : viable …` and `pay : Timing.chosen …` where `pairing` needs them (B=28/32);
  * `u : contact …`, which is where `tracks` comes from;
  * `seeds : xs j=(start B (r.2 j) (vs j),r.2 j)`, the encode round's seed choice. -/
namespace Coins.Account.CarrierAlign
open Paired PhysicalRanks

/-- `tracks` from `contact`, as at RepairLate:35, RepairFiber:47, RepairMarks:28,
Window36:256. -/
theorem tracks_of_contact {k : Fin 3} {B : ℕ} {x y : Ticket} {v : Role}
    (u : contact k B x y v) : tracks k ((Event.path k x).site B) B v y :=
  ⟨u.1.2.1,u.2⟩

/-- Lane alignment for any `B` on `[B+v.lag,46)`: `followsRole` (Pulse:52). -/
theorem lane_copies {k : Fin 3} {B t : ℕ} {x y : Ticket} {v : Role} {c : Tape}
    (u : contact k B x y v) (ca : exposes v.bits c ≠ 0)
    (lo : B+v.lag≤ t) (hi : t< 46) :
    copies (Event.path k y) (simulated B c v) ((Event.path k x).site B) B t :=
  followsRole (tracks_of_contact u) ca lo hi

/-- Target alignment for any `B` on `[B,46)`: `followsTarget` (Pulse:57), stated for
`goal B r.1`, which is definitionally `target B r`. -/
theorem goal_copies {n B t : ℕ} (k : Fin 3) {x : Ticket} {r : Draw n}
    (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) (lo : B≤ t) (hi : t< 46) :
    copies (Event.path k x) (goal B r.1) ((Event.path k x).site B) B t :=
  followsTarget (r:=r) k ta lo hi

/-- `Pairing` at `B∈{28,32}`: the existing `pairing` (RepairLate:28). -/
theorem pairing_late {n q z B : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {ys : OrderedOffers n} {i : Fin n} {v : Role} {r : Draw n}
    (cut : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : Timing.chosen k B x b ys i v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) :
    Pairing B ((Event.path k x).site B) (Event.path k (b i)) (Event.path k x)
      (simulated B (r.2 i) v) (goal B r.1) (B+v.lag) :=
  pairing cut fit pay ca ta

/-- `Pairing` at `B=36`: the existing `pair36` (Window36:252); any lag, no timing data. -/
theorem pairing_36 {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {i : Fin n}
    {v : Role} {r : Draw n}
    (u : contact k 36 x (b i) v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x 36 (46-36)) r.1 ≠ 0) :
    Pairing 36 ((Event.path k x).site 36) (Event.path k (b i)) (Event.path k x)
      (simulated 36 (r.2 i) v) (goal 36 r.1) (36+v.lag) :=
  pair36 (r:=r) u ca ta

/-- `Pairing` for any `B≤ 36` whose lane lands by date 36 (`B+v.lag≤ 36`).  The `post`/`base`
fields are the `followsRole`/`followsTarget` calls of `pairing` (RepairLate:65-66); `early`
and `mirror` hold by `arrival`'s first disjunct, so no timing data is needed. -/
theorem pairing_early {n B : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {i : Fin n}
    {v : Role} {r : Draw n}
    (depth : B≤ 36) (land : B+v.lag≤ 36) (u : contact k B x (b i) v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) :
    Pairing B ((Event.path k x).site B) (Event.path k (b i)) (Event.path k x)
      (simulated B (r.2 i) v) (goal B r.1) (B+v.lag) :=
  ⟨by omega,Or.inl land,Or.inl land,fun _ g t => followsRole (tracks_of_contact u) ca g t,
    fun _ g p => followsTarget (r:=r) k ta (by omega) p,depth⟩

/-- `ends` from `finishRows` (Finish:34), with the per-lane alignment given as `Pairing`. -/
theorem ends_of_alignment {n B : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {T K : Finset (Fin n)} {v : DrawRanks n} {xs : Fin n → Seed} {w : Contacts.Path}
    {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    (depth : B≤ 36) (late : sameLate (B/4) x.2 v.1)
    (lanes : ∀ j∈T, sameLate (B/4) (b j).2 (v.2 j))
    (align : ∀ j∈T, ∃ s, Pairing B ((Event.path k x).site B) (Event.path k (b j))
      (Event.path k x) (play (xs j)) w s)
    (hK : K=central (play ∘ xs) w 36 T) :
    ends w v T K xs :=
  ⟨hK,l,f,finishRows rows m pick depth late fun j h => ⟨lanes j h,align j h⟩⟩

/-- `ends` at `B∈{28,32}`: `finishRows` fed by `pairing`, for the seeds
`xs j=(start B (r.2 j) (vs j),r.2 j)` (so `play (xs j)` is `simulated B (r.2 j) (vs j)`)
and the goal path `goal B r.1`. -/
theorem ends_of_late {n q z B : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {ys : OrderedOffers n} {T K : Finset (Fin n)} {v : DrawRanks n}
    {xs : Fin n → Seed} {r : Draw n} {vs : Fin n → Role}
    {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (cut : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : ∀ j∈T, Timing.chosen k B x b ys j (vs j))
    (ca : ∀ j∈T, exposes (vs j).bits (r.2 j) ≠ 0)
    (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (seeds : ∀ j∈T, xs j=(start B (r.2 j) (vs j),r.2 j))
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    (late : sameLate (B/4) x.2 v.1)
    (lanes : ∀ j∈T, sameLate (B/4) (b j).2 (v.2 j))
    (hK : K=central (play ∘ xs) (goal B r.1) 36 T) :
    ends (goal B r.1) v T K xs :=
  ⟨hK,l,f,finishRows rows m pick (by omega) late fun j h =>
    ⟨lanes j h,B+(vs j).lag,by
      show Pairing _ _ _ _ (play (xs j)) _ _
      rw [seeds j h]
      exact pairing cut fit (pay j h) (ca j h) ta⟩⟩

/-- `ends` at `B=36`: `finishRows` fed by `pair36` (as `decoded36`, Window36:351). -/
theorem ends_of_36 {n : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {T K : Finset (Fin n)} {v : DrawRanks n}
    {xs : Fin n → Seed} {r : Draw n} {vs : Fin n → Role}
    {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (u : ∀ j∈T, contact k 36 x (b j) (vs j))
    (ca : ∀ j∈T, exposes (vs j).bits (r.2 j) ≠ 0)
    (ta : exposes (readBits x 36 (46-36)) r.1 ≠ 0)
    (seeds : ∀ j∈T, xs j=(start 36 (r.2 j) (vs j),r.2 j))
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    (late : sameLate (36/4) x.2 v.1)
    (lanes : ∀ j∈T, sameLate (36/4) (b j).2 (v.2 j))
    (hK : K=central (play ∘ xs) (goal 36 r.1) 36 T) :
    ends (goal 36 r.1) v T K xs :=
  ⟨hK,l,f,finishRows rows m pick le_rfl late fun j h =>
    ⟨lanes j h,36+(vs j).lag,by
      show Pairing _ _ _ _ (play (xs j)) _ _
      rw [seeds j h]
      exact pair36 (r:=r) (u j h) (ca j h) ta⟩⟩

/-- `ends` for any `B≤ 36` when every lane of `T` lands by 36: `finishRows` fed by the
`pairing_early` construction (inlined). -/
theorem ends_of_early {n B : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {T K : Finset (Fin n)} {v : DrawRanks n}
    {xs : Fin n → Seed} {r : Draw n} {vs : Fin n → Role}
    {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (depth : B≤ 36) (land : ∀ j∈T, B+(vs j).lag≤ 36)
    (u : ∀ j∈T, contact k B x (b j) (vs j))
    (ca : ∀ j∈T, exposes (vs j).bits (r.2 j) ≠ 0)
    (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (seeds : ∀ j∈T, xs j=(start B (r.2 j) (vs j),r.2 j))
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    (late : sameLate (B/4) x.2 v.1)
    (lanes : ∀ j∈T, sameLate (B/4) (b j).2 (v.2 j))
    (hK : K=central (play ∘ xs) (goal B r.1) 36 T) :
    ends (goal B r.1) v T K xs :=
  ⟨hK,l,f,finishRows rows m pick depth late fun j h =>
    ⟨lanes j h,B+(vs j).lag,by
      show Pairing _ _ _ _ (play (xs j)) _ _
      rw [seeds j h]
      exact ⟨by have := land j h;omega,Or.inl (land j h),Or.inl (land j h),
        fun _ g t => followsRole (tracks_of_contact (u j h)) (ca j h) g t,
        fun _ g p => followsTarget (r:=r) k ta (by omega) p,depth⟩⟩⟩

#print axioms tracks_of_contact
#print axioms lane_copies
#print axioms goal_copies
#print axioms pairing_late
#print axioms pairing_36
#print axioms pairing_early
#print axioms ends_of_alignment
#print axioms ends_of_late
#print axioms ends_of_36
#print axioms ends_of_early

end Coins.Account.CarrierAlign

/-! ## 6. Transport of `Contacts.Valid` across `copies` (the `normal` relabelling)

MOCK-CHECKED (bodies and the two definitions byte-identical to hlfits/MockFits.lean §6).

`normal z B t` is the translation `y ↦ y - 2^(t-B)·z (mod 2049)` (Silence:83): a bijection
of `Site` at each date (`normalEq`) that commutes with `step` from `t` to `t+1` for `B≤ t`
(`normalStep`).  It is the SAME map for every lane and for the goal at a given date:
`lane_copies` and `goal_copies` both use `z=(Event.path k x).site B` and the same `B`.
`Visited`/`Sent`/`Joined`/`Sibling`/`GoodSend` compare sites of all paths at one date (or a
`step` of them), so they are invariant; the rank words are untouched.  `Joined (45-t) (t+1)`
reads lane sites up to date 46; date 46 follows from date 45 by `follows` (`site_copies`).

  * `valid_copies`   : all lanes aligned on `[t,46)`, goal at `t`, `B≤ t< 46` ⇒ carrier `Valid`
                       ↔ physical `Valid` (the full-alignment case).
  * `validOn_copies` : lane `h` aligned only on `[L h,46)`.  The physical input is `ValidOn`,
                       the same test with every lane used at date `τ` only when `L h≤ τ`.
  * `validOn_of_valid`: at dates `t≥ max L` the plain physical `Valid` is `ValidOn`.
  * `valid_sub`/`valid_of_active`: `Valid` only gains from extra lanes.
  * `offered_of_physical`: `offered` at dates `s..35` from `ValidOn` at those dates, `B≤ s`. -/
namespace Coins.Account.CarrierValid
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
theorem site_copies {B t : ℕ} {z : Site} {c c' : Contacts.Path} (l : B≤ t) (h : copies c c' z B t) :
    c'.site (t+1)=AnyCut.normal z B (t+1) (c.site (t+1)) := by
  rw [c'.follows,c.follows,h.1,h.2,normalStep z l]

theorem visited_copies {H : Type} {a a' : H → Contacts.Path} {z : Site} {B t : ℕ}
    (al : ∀ h,(a' h).site t=AnyCut.normal z B t ((a h).site t)) (y : Site) :
    Visited (paths a') t (AnyCut.normal z B t y) ↔ Visited (paths a) t y := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,(normalEq z B t _ _).mp ((al h).symm.trans e)⟩
  · rintro ⟨h,e⟩
    exact ⟨h,(al h).trans (congrArg _ e)⟩

theorem send_copies {H : Type} {a a' : H → Contacts.Path} {z : Site} {B t : ℕ} (l : B≤ t)
    (al : ∀ h,copies (a h) (a' h) z B t) (h : H) :
    step ((paths a').pos h t) (!((paths a').dir h t)) =
      AnyCut.normal z B (t+1) (step ((paths a).pos h t) (!((paths a).dir h t))) := by
  show step ((a' h).site t) (!((a' h).dir t)) = AnyCut.normal z B (t+1) (step ((a h).site t) (!((a h).dir t)))
  rw [(al h).1,(al h).2,normalStep z l]

theorem sent_copies {H : Type} {a a' : H → Contacts.Path} {z : Site} {B t : ℕ} (l : B≤ t)
    (al : ∀ h,copies (a h) (a' h) z B t) (y : Site) :
    Sent (paths a') t (AnyCut.normal z B (t+1) y) ↔ Sent (paths a) t y := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,(normalEq z B (t+1) _ _).mp ((send_copies l al h).symm.trans e)⟩
  · rintro ⟨h,e⟩
    exact ⟨h,(send_copies l al h).trans (congrArg _ e)⟩

/-- Every lane aligned on `[t₀,46)` (and `B≤ t₀< 46`): `Joined` is invariant under `normal`
at every date `τ≥ t₀` with horizon `τ+m≤ 46`. -/
theorem joined_copies {H : Type} {a a' : H → Contacts.Path} {z : Site} {B t₀ : ℕ}
    (lo : B≤ t₀) (hi : t₀< 46)
    (lanes : ∀ h σ,t₀≤ σ → σ< 46 → copies (a h) (a' h) z B σ) :
    ∀ m τ (y : Site),t₀≤ τ → τ+m≤ 46 →
      (Contacts.Joined (paths a') m τ (AnyCut.normal z B τ y) ↔ Contacts.Joined (paths a) m τ y) := by
  have pos : ∀ h σ,t₀≤ σ → σ≤ 46 → (a' h).site σ=AnyCut.normal z B σ ((a h).site σ) := by
    intro h σ g k
    rcases Nat.lt_or_ge σ 46 with p|p
    · exact (lanes h σ g p).1
    · rw [show σ=45+1 by omega]
      exact site_copies (by omega) (lanes h 45 (by omega) (by omega))
  intro m
  induction m with
  | zero =>
    intro τ y g _
    exact visited_copies (fun h => pos h τ g (by omega)) y
  | succ m ih =>
    intro τ y g k
    simp only [Contacts.Joined]
    refine forall_congr' fun b => ?_
    rw [←normalStep z (by omega)]
    exact or_congr (ih (τ+1) _ (by omega) (by omega))
      (sent_copies (by omega) (fun h => lanes h τ g (by omega)) _)

/-- **Transport of `Valid`.**  If every lane is aligned (`copies`, same `z` and `B`) on
`[t,46)` and the goal at `t`, with `B≤ t< 46`, the carrier `Valid` at `t` is equivalent to the
physical one, for the same rank words `u v`. -/
theorem valid_copies {H : Type} {a a' : H → Contacts.Path} {w w' : Contacts.Path} {z : Site} {B t : ℕ}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} (lo : B≤ t) (hi : t< 46)
    (lanes : ∀ h σ,t≤ σ → σ< 46 → copies (a h) (a' h) z B σ)
    (goal : copies w w' z B t) :
    Contacts.Valid (paths a') w' u v t ↔ Contacts.Valid (paths a) w u v t := by
  have j := joined_copies lo hi lanes (45-t) (t+1) (Sibling w t) (by omega) (by omega)
  rw [←goal.sibling lo] at j
  have g : GoodSend (paths a') w' u v t ↔ GoodSend (paths a) w u v t := by
    refine exists_congr fun h => and_congr_left' ?_
    rw [send_copies lo (fun h => lanes h t le_rfl hi) h,goal.sibling lo,normalEq]
  exact or_congr j g

theorem joined_sub {H H' : Type} (e : H' → H) {a : H → Contacts.Path} :
    ∀ m τ (y : Site),Contacts.Joined (paths (a ∘ e)) m τ y → Contacts.Joined (paths a) m τ y := by
  intro m
  induction m with
  | zero =>
    rintro τ y ⟨h,k⟩
    exact ⟨e h,k⟩
  | succ m ih =>
    intro τ y k b
    rcases k b with p|⟨h,p⟩
    · exact Or.inl (ih _ _ p)
    · exact Or.inr ⟨e h,p⟩

/-- `Valid` only gains from extra lanes. -/
theorem valid_sub {H H' : Type} (e : H' → H) {a : H → Contacts.Path} {w : Contacts.Path}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ}
    (k : Contacts.Valid (paths (a ∘ e)) w (fun i => u (e i)) v t) : Contacts.Valid (paths a) w u v t := by
  rcases k with p|⟨h,p⟩
  · exact Or.inl (joined_sub e _ _ _ p)
  · exact Or.inr ⟨e h,p⟩

/-- **Partial alignment.**  Only the lanes `e i` need be aligned on `[t,46)`; the physical
test must then be passed by those lanes alone (the pre-alignment obligation). -/
theorem valid_of_active {H H' : Type} (e : H' → H) {a a' : H → Contacts.Path} {w w' : Contacts.Path}
    {z : Site} {B t : ℕ} {u : H → ℕ → ℕ} {v : ℕ → ℕ} (lo : B≤ t) (hi : t< 46)
    (lanes : ∀ i σ,t≤ σ → σ< 46 → copies (a (e i)) (a' (e i)) z B σ)
    (goal : copies w w' z B t)
    (phys : Contacts.Valid (paths (a ∘ e)) w (fun i => u (e i)) v t) :
    Contacts.Valid (paths a') w' u v t :=
  valid_sub e ((valid_copies (a:=a ∘ e) (a':=a' ∘ e) lo hi lanes goal).mpr phys)


/-- `Joined` in which a lane may be used at date `τ` only inside its window, `L h≤ τ`. -/
def JoinedOn {H : Type} (p : Tapes H) (L : H → ℕ) : ℕ → ℕ → Site → Prop
  | 0,t,x => ∃ h,L h≤ t ∧ p.pos h t=x
  | n+1,t,x => ∀ b,JoinedOn p L n (t+1) (step x b) ∨
      ∃ h,L h≤ t ∧ step (p.pos h t) (!(p.dir h t))=step x b

/-- `Valid` with every lane used only inside its window (the per-lane-window physical test). -/
def ValidOn {H : Type} (p : Tapes H) (L : H → ℕ) (w : Contacts.Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)
    (t : ℕ) : Prop :=
  JoinedOn p L (45-t) (t+1) (Sibling w t) ∨
    ∃ h,L h≤ t ∧ step (p.pos h t) (!(p.dir h t))=Sibling w t ∧ v t≤ u h t

theorem send_one {B t : ℕ} {z : Site} {c c' : Contacts.Path} (l : B≤ t) (h : copies c c' z B t) :
    step (c'.site t) (!(c'.dir t))=AnyCut.normal z B (t+1) (step (c.site t) (!(c.dir t))) := by
  rw [h.1,h.2,normalStep z l]

/-- Per-lane windows `[L h,46)` (`L h≤ 45`), dates `τ≥ B`: the windowed physical `Joined`
gives the carrier `Joined` at the `normal` image. -/
theorem joinedOn_copies {H : Type} {a a' : H → Contacts.Path} {z : Site} {B : ℕ} {L : H → ℕ}
    (hB : B≤ 45) (top : ∀ h,L h≤ 45) (lanes : ∀ h σ,L h≤ σ → σ< 46 → copies (a h) (a' h) z B σ) :
    ∀ m τ (y : Site),B≤ τ → τ+m≤ 46 →
      JoinedOn (paths a) L m τ y → Contacts.Joined (paths a') m τ (AnyCut.normal z B τ y) := by
  intro m
  induction m with
  | zero =>
    rintro τ y g k ⟨h,l,e⟩
    refine ⟨h,?_⟩
    rcases Nat.lt_or_ge τ 46 with p|p
    · exact ((lanes h τ l p).1).trans (congrArg _ e)
    · have q : τ=45+1 := by omega
      subst q
      exact (site_copies (by omega) (lanes h 45 (top h) (by omega))).trans (congrArg _ e)
  | succ m ih =>
    intro τ y g k e b
    rw [←normalStep z g]
    rcases e b with p|⟨h,l,p⟩
    · exact Or.inl (ih (τ+1) _ (by omega) (by omega) p)
    · exact Or.inr ⟨h,(send_one g (lanes h τ l (by omega))).trans (congrArg _ p)⟩

/-- **Transport with per-lane windows.**  Goal aligned at `t`, lane `h` aligned on
`[L h,46)`: the windowed physical test gives the carrier `Valid`. -/
theorem validOn_copies {H : Type} {a a' : H → Contacts.Path} {w w' : Contacts.Path} {z : Site} {B t : ℕ}
    {L : H → ℕ} {u : H → ℕ → ℕ} {v : ℕ → ℕ} (lo : B≤ t) (hi : t< 46) (top : ∀ h,L h≤ 45)
    (lanes : ∀ h σ,L h≤ σ → σ< 46 → copies (a h) (a' h) z B σ)
    (goal : copies w w' z B t)
    (k : ValidOn (paths a) L w u v t) : Contacts.Valid (paths a') w' u v t := by
  rcases k with p|⟨h,l,p,q⟩
  · refine Or.inl ?_
    rw [goal.sibling lo]
    exact joinedOn_copies (by omega) top lanes (45-t) (t+1) _ (by omega) (by omega) p
  · exact Or.inr ⟨h,(send_one lo (lanes h t l hi)).trans (by rw [goal.sibling lo];exact congrArg _ p),q⟩

theorem joinedOn_of_joined {H : Type} {p : Tapes H} {L : H → ℕ} {t₀ : ℕ}
    (early : ∀ h,L h≤ t₀) :
    ∀ m τ (y : Site),t₀≤ τ → Contacts.Joined p m τ y → JoinedOn p L m τ y := by
  intro m
  induction m with
  | zero =>
    rintro τ y g ⟨h,e⟩
    exact ⟨h,(early h).trans g,e⟩
  | succ m ih =>
    intro τ y g k b
    rcases k b with e|⟨h,e⟩
    · exact Or.inl (ih _ _ (by omega) e)
    · exact Or.inr ⟨h,(early h).trans (by omega),e⟩

/-- Once every lane is inside its window (`L h≤ t`) the windowed test is the plain one. -/
theorem validOn_of_valid {H : Type} {p : Tapes H} {L : H → ℕ} {w : Contacts.Path}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ} (early : ∀ h,L h≤ t)
    (k : Valid p w u v t) : ValidOn p L w u v t := by
  rcases k with e|⟨h,e⟩
  · exact Or.inl (joinedOn_of_joined early _ _ _ (by omega) e)
  · exact Or.inr ⟨h,early h,e⟩

/-- At each offered date `t∈[s,36)`, `B≤ s`: the carrier `Valid` from the windowed physical
test (goal aligned on `[s,46)`, lane `h` on `[L h,46)`). -/
theorem carrier_valid {H : Type} {p a : H → Contacts.Path} {x w : Contacts.Path} {z : Site} {B s : ℕ}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} {L : H → ℕ} (hB : B≤ s) (top : ∀ h,L h≤ 45)
    (lanes : ∀ h σ,L h≤ σ → σ< 46 → copies (p h) (a h) z B σ)
    (goal : ∀ σ,s≤ σ → σ< 46 → copies x w z B σ)
    (phys : ∀ t,s≤ t → t< 36 → ValidOn (paths p) L x u v t) :
    ∀ t,s≤ t → t< 36 → Contacts.Valid (paths a) w u v t :=
  fun t g k => validOn_copies (by omega) (by omega) top lanes (goal t g (by omega)) (phys t g k)

/-- `offered` from the windowed physical tests through `normal` (§6 composed with
`offered_of_window`): `p`/`x` the physical lanes and target, `a`/`w` the carrier lanes and
goal, `L h` the first aligned date of lane `h` (`B+(vs h).lag` in `lane_copies`). -/
theorem offered_of_physical {n : ℕ} {R : Ranks (Fin n)} {q f : ℕ}
    {p a : Fin n → Contacts.Path} {x w : Contacts.Path} {z : Site} {B s : ℕ}
    {L : Fin n → ℕ} (h4 : s%4=0) (hs : s≤ 36) (hB : B≤ s) (top : ∀ h,L h≤ 45)
    (lanes : ∀ h σ,L h≤ σ → σ< 46 → copies (p h) (a h) z B σ)
    (goal : ∀ σ,s≤ σ → σ< 46 → copies x w z B σ)
    (phys : ∀ t,s≤ t → t< 36 →
      ValidOn (paths p) L x (stripDigits R.1) (Paths.ordinary R.2) t) :
    offered (datesFrom s) q f R a w := by
  apply offered_of_window (h4:=h4) (hs:=hs)
  exact carrier_valid hB top lanes goal phys

#print axioms site_copies
#print axioms visited_copies
#print axioms send_copies
#print axioms sent_copies
#print axioms joined_copies
#print axioms valid_copies
#print axioms joined_sub
#print axioms valid_sub
#print axioms valid_of_active
#print axioms send_one
#print axioms joinedOn_copies
#print axioms validOn_copies
#print axioms joinedOn_of_joined
#print axioms validOn_of_valid
#print axioms carrier_valid
#print axioms offered_of_physical

end Coins.Account.CarrierValid

/-! ## 7. First contact discharges the pre-alignment test

MOCK-CHECKED (bodies and `InFrameCone` byte-identical to hlfits/MockFits.lean §7).

Frame: target site `z` at date `B`; normal coordinate `normal z B τ`.  The target cone at
generation `g=τ-B` is `[0,2^g)` (`InFrameCone`, vacuous from generation 11, where it wraps).
  * `fc_near`  : a parent of a cone site is in the cone or at an alternate site
                 `1024+[0,2^g]` (the `allowed` offsets);
  * `fc_at`/`fc_reach`: alternate site, or cone site, at generation `g` ⇒ a `contact` with lag
                 `≤ g` (bits `readBits`, `readBitsOk`);
  * `fc_cover` : at generation 10 cone ∪ alternate is the whole ring ⇒ every lane has a contact
                 with lag `≤ 10` (`B≤ 35`); `fc_exists` (with `chooseFirst`): first contacts exist;
  * `fc_target`/`fc_step`: the target, hence `Sibling` at every `t≥ B`, and all its
                 descendants used by `Joined`, stay in the cone;
  * `fc_parent`: a first-contact lane with a child in the cone at `τ+1` has `B+lag≤ τ`;
  * `validOn_of_first`: physical `Valid` at `t∈[B,45)` ⇒ `ValidOn … (B+lag)` at `t`;
  * `offered_of_first`: `offered` from the physical `Valid` at `s..35`. -/
namespace Coins.Account.CarrierFirst
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid
/-- Normal coordinate inside the target cone of `B` (no constraint from generation 11 on). -/
def InFrameCone (z : Site) (B τ : ℕ) (y : Site) : Prop :=
  11≤ τ-B ∨ ((AnyCut.normal z B τ y).val:ℤ) < Geometry.size (τ-B)

/-- A parent of a cone site is in the cone or at an alternate site of the same generation. -/
theorem fc_near {z : Site} {B g : ℕ} (s : Site) (c : Bool)
    (h : ((AnyCut.normal z B (B+g+1) (step s c)).val:ℤ) < Geometry.size (g+1)) :
    ((AnyCut.normal z B (B+g) s).val:ℤ) < Geometry.size g ∨
      (1024≤((AnyCut.normal z B (B+g) s).val:ℤ) ∧ ((AnyCut.normal z B (B+g) s).val:ℤ)≤ 1024+Geometry.size g) := by
  rw [normalStep z (by omega),size_succ] at h
  have l := (AnyCut.normal z B (B+g) s).isLt
  have b : c.toNat≤ 1 := by cases c <;> decide
  simp only [step] at h
  omega

/-- A lane at normal coordinate `o` at date `B+g` (`o=0` at `g=0`, or `o` alternate) has a
contact role with lag `g`. -/
theorem fc_at {k : Fin 3} {B g : ℕ} {r y : Ticket} (hg : B+g≤ 45) (o : ℤ)
    (ho : ((AnyCut.normal ((Event.path k r).site B) B (B+g) ((Event.path k y).site (B+g))).val:ℤ)=o)
    (ok : (g=0 ∧ o=0) ∨ (1024≤ o ∧ o≤ 1024+Geometry.size g)) :
    ∃ w,contact k B r y w ∧ w.lag=g := by
  obtain ⟨len,tr⟩ := readBitsOk y (B+g) (46-(B+g))
  have e : ((AnyCut.normal ((Event.path k r).site B) B (B+g) ((Event.path k y).site (B+g))).val:ℤ) =
      ((((Event.path k y).site (B+g)).val:ℤ) - Geometry.size g*((Event.path k r).site B).val) % 2049 := by
    simp only [AnyCut.normal,siteAt,Nat.add_sub_cancel_left]
    omega
  refine ⟨⟨g,o,readBits y (B+g) (46-(B+g))⟩,⟨⟨hg,by dsimp only;omega,ok⟩,?_,tr⟩,rfl⟩
  simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false]
  omega

/-- A lane in the target cone at generation `g` has a contact with lag `≤ g`. -/
theorem fc_reach {k : Fin 3} {B : ℕ} {r y : Ticket} :
    ∀ g,B+g≤ 45 →
      ((AnyCut.normal ((Event.path k r).site B) B (B+g) ((Event.path k y).site (B+g))).val:ℤ) <
        Geometry.size g → ∃ w,contact k B r y w ∧ w.lag≤ g := by
  intro g
  induction g with
  | zero =>
    intro hg h
    simp only [Geometry.size,pow_zero] at h
    obtain ⟨w,c,l⟩ := fc_at (k:=k) (r:=r) (y:=y) hg _ rfl (Or.inl ⟨rfl,by omega⟩)
    exact ⟨w,c,by omega⟩
  | succ g ih =>
    intro hg h
    rw [show B+(g+1)=B+g+1 by omega,(Event.path k y).follows] at h
    rcases fc_near _ _ h with p|p
    · obtain ⟨w,c,l⟩ := ih (by omega) p
      exact ⟨w,c,by omega⟩
    · obtain ⟨w,c,l⟩ := fc_at (k:=k) (r:=r) (y:=y) (g:=g) (by omega) _ rfl (Or.inr p)
      exact ⟨w,c,by omega⟩

/-- Coverage at generation 10: every lane has a contact with lag `≤ 10`. -/
theorem fc_cover {k : Fin 3} {B : ℕ} {r y : Ticket} (h35 : B≤ 35) :
    ∃ w,contact k B r y w ∧ w.lag≤ 10 := by
  have l := (AnyCut.normal ((Event.path k r).site B) B (B+10) ((Event.path k y).site (B+10))).isLt
  have e : Geometry.size 10=1024 := rfl
  by_cases c : ((AnyCut.normal ((Event.path k r).site B) B (B+10)
      ((Event.path k y).site (B+10))).val:ℤ) < Geometry.size 10
  · exact fc_reach 10 (by omega) c
  · obtain ⟨w,d,m⟩ := fc_at (k:=k) (r:=r) (y:=y) (g:=10) (by omega)
      ((AnyCut.normal ((Event.path k r).site B) B (B+10) ((Event.path k y).site (B+10))).val:ℤ) rfl
      (Or.inr ⟨by omega,by omega⟩)
    exact ⟨w,d,by omega⟩

/-- Every lane has a first-contact role (`chooseFirst` after `fc_cover`). -/
theorem fc_exists {k : Fin 3} {B : ℕ} {r y : Ticket} (h35 : B≤ 35) :
    ∃ v,firstContact k B r y v := by
  obtain ⟨w,c,_⟩ := fc_cover (k:=k) (r:=r) (y:=y) h35
  exact chooseFirst c

theorem fc_step {z : Site} {B τ : ℕ} {y : Site} (l : B≤ τ) (h : InFrameCone z B τ y) (b : Bool) :
    InFrameCone z B (τ+1) (step y b) := by
  rcases h with h|h
  · exact Or.inl (by omega)
  by_cases g : 11≤ τ+1-B
  · exact Or.inl g
  refine Or.inr ?_
  have m := size_mono (show τ-B≤ 10 by omega)
  have e : Geometry.size 10=1024 := rfl
  have c : b.toNat≤ 1 := by cases b <;> decide
  rw [normalStep z l,show τ+1-B=τ-B+1 by omega,size_succ]
  simp only [step]
  omega

/-- The target stays in its own cone from `B` on. -/
theorem fc_target {k : Fin 3} {B : ℕ} {r : Ticket} :
    ∀ τ,B≤ τ → InFrameCone ((Event.path k r).site B) B τ ((Event.path k r).site τ) := by
  intro τ l
  induction τ,l using Nat.le_induction with
  | base =>
    refine Or.inr ?_
    simp only [AnyCut.normal,siteAt,Nat.sub_self,Geometry.size,pow_zero,one_mul]
    omega
  | succ τ l ih =>
    rw [(Event.path k r).follows]
    exact fc_step l ih _

/-- **First contact bounds the window.**  A lane whose role is its first contact, and one of
whose children at `τ+1` lies in the target cone, has `B+lag≤ τ`. -/
theorem fc_parent {k : Fin 3} {B τ : ℕ} {r y : Ticket} {v : Role}
    (cf : firstContact k B r y v) (h35 : B≤ 35) (l : B≤ τ) (h45 : τ≤ 45) (c : Bool)
    (hc : InFrameCone ((Event.path k r).site B) B (τ+1) (step ((Event.path k y).site τ) c)) :
    B+v.lag≤ τ := by
  by_cases g : 10≤ τ-B
  · obtain ⟨w,d,m⟩ := fc_cover (k:=k) (r:=r) (y:=y) h35
    have := cf.2.1 w d
    omega
  obtain ⟨g',rfl⟩ : ∃ g',τ=B+g' := ⟨τ-B,by omega⟩
  rcases hc with e|e
  · omega
  rw [show B+g'+1-B=g'+1 by omega] at e
  rcases fc_near _ _ e with p|p
  · obtain ⟨w,d,m⟩ := fc_reach g' (by omega) p
    have := cf.2.1 w d
    omega
  · obtain ⟨w,d,m⟩ := fc_at (k:=k) (r:=r) (y:=y) (g:=g') (by omega) _ rfl (Or.inr p)
    have := cf.2.1 w d
    omega

theorem fc_joined {k : Fin 3} {B : ℕ} {r : Ticket} {H : Type} {y : H → Ticket}
    {vs : H → Role} (cf : ∀ h,firstContact k B r (y h) (vs h)) (h35 : B≤ 35) :
    ∀ m τ (x : Site),B< τ → τ+m≤ 46 → InFrameCone ((Event.path k r).site B) B τ x →
      Contacts.Joined (paths fun h => Event.path k (y h)) m τ x →
        JoinedOn (paths fun h => Event.path k (y h)) (fun h => B+(vs h).lag) m τ x := by
  intro m
  induction m with
  | zero =>
    rintro τ x g n c ⟨h,e⟩
    obtain ⟨τ',rfl⟩ : ∃ τ',τ=τ'+1 := ⟨τ-1,by omega⟩
    have q : InFrameCone ((Event.path k r).site B) B (τ'+1)
        (step ((Event.path k (y h)).site τ') ((Event.path k (y h)).dir τ')) := by
      rw [←(Event.path k (y h)).follows,show (Event.path k (y h)).site (τ'+1)=x from e]
      exact c
    refine ⟨h,?_,e⟩
    show B+(vs h).lag≤ τ'+1
    have := fc_parent (cf h) h35 (by omega) (by omega) _ q
    omega
  | succ m ih =>
    intro τ x g n c j b
    have c' := fc_step (by omega) c b
    rcases j b with p|⟨h,e⟩
    · exact Or.inl (ih (τ+1) _ (by omega) (by omega) c' p)
    · have q : InFrameCone ((Event.path k r).site B) B (τ+1)
          (step ((Event.path k (y h)).site τ) (!(Event.path k (y h)).dir τ)) := by
        rw [show step ((Event.path k (y h)).site τ) (!(Event.path k (y h)).dir τ)=step x b
          from e]
        exact c'
      exact Or.inr ⟨h,fc_parent (cf h) h35 (by omega) (by omega) _ q,e⟩

/-- **The pre-alignment obligation, discharged.**  With first-contact roles and `B≤ t< 45`,
the physical `Valid` at `t` is the windowed `ValidOn` with `L h=B+lag_h`. -/
theorem validOn_of_first {k : Fin 3} {B t : ℕ} {r : Ticket} {H : Type} {y : H → Ticket}
    {vs : H → Role} {u : H → ℕ → ℕ} {v : ℕ → ℕ}
    (cf : ∀ h,firstContact k B r (y h) (vs h)) (h35 : B≤ 35) (lo : B≤ t) (hi : t< 45)
    (hv : Contacts.Valid (paths fun h => Event.path k (y h)) (Event.path k r) u v t) :
    ValidOn (paths fun h => Event.path k (y h)) (fun h => B+(vs h).lag) (Event.path k r) u v t := by
  have sib := fc_step lo (fc_target (k:=k) (r:=r) t lo) (!(Event.path k r).dir t)
  rcases hv with j|⟨h,e,q⟩
  · exact Or.inl (fc_joined cf h35 (45-t) (t+1) _ (by omega) (by omega) sib j)
  · have c : InFrameCone ((Event.path k r).site B) B (t+1)
        (step ((Event.path k (y h)).site t) (!(Event.path k (y h)).dir t)) := by
      rw [show step ((Event.path k (y h)).site t) (!(Event.path k (y h)).dir t)=
        Sibling (Event.path k r) t from e]
      exact sib
    exact Or.inr ⟨h,fc_parent (cf h) h35 lo (by omega) _ c,e,q⟩

/-- **`offered` from the physical tests.**  First-contact roles `vs` (they exist: `fc_exists`),
carrier lanes `simulated B (r.2 i) (vs i)` (= `play (start B (r.2 i) (vs i),r.2 i)`), goal
`goal B r.1`, `B≤ s`, `B≤ 35`.  Hypotheses: `ca` for every lane, `ta`, and the physical
`Contacts.Valid` at the offered dates (`Event.regular.1` under the §2 rank identification). -/
theorem offered_of_first {n s B : ℕ} {R : Ranks (Fin n)} {q f : ℕ} {k : Fin 3} {xt : Ticket}
    {b : Bucket n} {r : Draw n} {vs : Fin n → Role}
    (h4 : s%4=0) (hs : s≤ 36) (hB : B≤ s) (h35 : B≤ 35)
    (cf : ∀ i,firstContact k B xt (b i) (vs i))
    (ca : ∀ i,exposes (vs i).bits (r.2 i) ≠ 0)
    (ta : exposes (readBits xt B (46-B)) r.1 ≠ 0)
    (reg : ∀ t,s≤ t → t< 36 →
      Contacts.Valid (paths fun i => Event.path k (b i)) (Event.path k xt)
        (stripDigits R.1) (Paths.ordinary R.2) t) :
    offered (datesFrom s) q f R (fun i => simulated B (r.2 i) (vs i)) (goal B r.1) := by
  apply offered_of_physical (p:=fun i => Event.path k (b i))
    (a:=fun i => simulated B (r.2 i) (vs i)) (x:=Event.path k xt) (w:=goal B r.1)
    (z:=(Event.path k xt).site B) (L:=fun i => B+(vs i).lag) h4 hs hB
    (fun i => (cf i).1.1.1)
    (fun i σ l h => followsRole (tracks_of_contact (cf i).1) (ca i) l h)
    (fun σ g h => followsTarget (r:=r) k ta (by omega) h)
  exact fun t g h => validOn_of_first cf h35 (by omega) (by omega) (reg t g h)

#print axioms fc_near
#print axioms fc_at
#print axioms fc_reach
#print axioms fc_cover
#print axioms fc_exists
#print axioms fc_step
#print axioms fc_target
#print axioms fc_parent
#print axioms fc_joined
#print axioms validOn_of_first
#print axioms offered_of_first

end Coins.Account.CarrierFirst

/-! ## 8. Rank identification and the encode tapes (`reg`, `ca`, `ta` discharged)

MOCK-CHECKED (bodies and `turnTape` byte-identical to hlfits/MockFits.lean §8).

  * `reg_of_regular`: with draw ranks `v=(x.2,fun j => (b j).2)`, `stripDigits (symbols v).1 j`
    is `Event.digits (b j)` and `Paths.ordinary (symbols v).2` is `Event.digits x` up to
    beta/eta, and `paths (Event.path k ∘ b)` is `Event.tapes k b`; so `Event.regular.1` IS the
    carrier test (proof term `h.1`, no relabelling needed).
  * `turnTape x i = Event.turn x (45-i)`; `exposes_turn`: a word of the ticket's own turns
    ending at date 45 is exposed by `turnTape` (no repository lemma did this; `read`
    (FirstRoleAll:52) builds roles from `visible`, not tapes).
  * `offered_of_event`: `offered` from `Event.regular k b xt`, carrier tapes
    `turnTape xt`/`turnTape (b i)`, first-contact roles; hypotheses `B≤ s`, `B≤ 35`, `cf`. -/
namespace Coins.Account.CarrierEvent
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
/-- **Rank identification.**  With `v=(x.2,fun j => (b j).2)` (the physical ranks), the carrier
words of `symbols v` are the physical digit words, and the carrier test is `Event.valid`
definitionally: `Event.regular.1` is `reg` verbatim. -/
theorem reg_of_regular {n : ℕ} {k : Fin 3} {b : Bucket n} {x : Ticket}
    (h : Event.regular k b x) :
    ∀ t,t< 44 → Contacts.Valid (paths fun i => Event.path k (b i)) (Event.path k x)
      (stripDigits (symbols (x.2,fun j => (b j).2)).1)
      (Paths.ordinary (symbols (x.2,fun j => (b j).2)).2) t :=
  h.1

/-- **Rank identification.**  For the encode draw `v = (x.2,fun j => (b j).2)` the carrier rank
words of `symbols v` ARE the physical digit words of `Event.valid`, as functions of the date
(every `t`, no range restriction): lane `j` reads `Event.digits (b j)` and the target reads
`Event.digits x`.  Definitional: `stripDigits y j = Paths.ordinary (fun i => y i j)`,
`symbols v = (fun i j => (Paths.splitRanks (v.2 j)).1 i,(Paths.splitRanks v.1).1)`,
`Event.digits x = Paths.ordinary (Paths.splitRanks x.2).1`; the two sides agree up to eta. -/
theorem rank_ident {n : ℕ} (b : Bucket n) (x : Ticket) :
    stripDigits (symbols (x.2,fun j => (b j).2)).1 = Event.digits ∘ b ∧
      Paths.ordinary (symbols (x.2,fun j => (b j).2)).2 = Event.digits x :=
  ⟨rfl,rfl⟩

/-- The turn tape of a ticket, read backwards (`bitAt (turnTape x) t = Event.turn x t`). -/
def turnTape (x : Ticket) : Tape := fun i => Event.turn x (45-i.val)

/-- A tape built from a ticket's turns exposes every word of its turns ending at date 45. -/
theorem exposes_turn {x : Ticket} {c : ℕ} {ys : List Bool} (e : turns x c ys)
    (l : c+ys.length=46) : exposes ys (turnTape x) ≠ 0 := by
  have one : exposes ys (turnTape x) = 1 := by
    unfold exposes
    refine Finset.prod_eq_one fun i _ => ?_
    split
    · rename_i g
      rw [Masks.ind,if_pos]
      show Event.turn x (45-i.val) = ys.reverse[i.val]?.getD false
      rw [List.getElem?_reverse g,turnsAt e (by omega)]
      congr 1
      omega
    · rfl
  rw [one]
  exact one_ne_zero

/-- **`offered` from `Event.regular`.**  Encode round: draw ranks `(xt.2,fun j => (b j).2)`,
carrier tapes `turnTape xt` / `turnTape (b i)`, first-contact roles `vs`.  Only `B≤ s`,
`B≤ 35` and the role choice remain; `ca`, `ta` and `reg` are discharged. -/
theorem offered_of_event {n s B : ℕ} {q f : ℕ} {k : Fin 3} {xt : Ticket} {b : Bucket n}
    {vs : Fin n → Role} (h4 : s%4=0) (hs : s≤ 36) (hB : B≤ s) (h35 : B≤ 35)
    (cf : ∀ i,firstContact k B xt (b i) (vs i)) (h : Event.regular k b xt) :
    offered (datesFrom s) q f (symbols (xt.2,fun j => (b j).2))
      (fun i => simulated B (turnTape (b i)) (vs i)) (goal B (turnTape xt)) := by
  apply offered_of_first (h4:=h4) (hs:=hs) (hB:=hB) (h35:=h35) (cf:=cf)
    (r:=(turnTape xt,fun i => turnTape (b i)))
  all_goals first
    | assumption
    | exact fun i => exposes_turn (cf i).1.2.2 (cf i).1.1.2.1
    | exact exposes_turn (readBitsOk xt B (46-B)).2 (by rw [(readBitsOk xt B (46-B)).1];omega)
    | exact fun t g l => reg_of_regular h t (by omega)

#print axioms reg_of_regular
#print axioms rank_ident
#print axioms exposes_turn
#print axioms offered_of_event

end Coins.Account.CarrierEvent

/-! ## 9. `ends`, `qualifies`, `fits` and `one` for the encode round

MOCK-CHECKED (bodies, `seedsOf`, `roundOf` byte-identical to hlfits/MockFits.lean §9).

Encode round for a win `(b,xt)` at anchor `B` (the failure date, fixed on `wins k n B m`):
  `roundOf B b xt vs = ((xt.2,fun j => (b j).2),turnTape xt,seedsOf B b vs)`,
  `seedsOf B b vs i = (start B (turnTape (b i)) (vs i),turnTape (b i))`, `vs` first contacts.
  * `ends_of_pinned`: `ends` from `Plan.pinned36` (= `rows`,`m`,`pick`; `Plan.anchor` gets it
    from `Event.regular`), `late`/`lanes` by `rfl` (draw ranks = physical ranks), `land` by
    `fc_land` (`fc_cover`, `B≤ 26`), `ca`/`ta` by `exposes_turn`, `hK` by the choice
    `K = central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T`.
  * `qualifies_of_pinned`/`allEvent_of_event`/`fits_of_event`: hypotheses `key` (the `live`
    description of `K`), `dom` (the team `(T,K)` is in `D i`), `hot` (`H i` is the `live`-at-`s`
    vector), `pool` (seeds in `S i`), `hc` (copy `< cp i`).
  * `encode_injOn`: injective provided index and copy determine the route owners `·.1.1`
    (not recoverable from the round: `normal` forgets absolute sites and `Event.path` reads
    only `owner = ·.1.1 % width k`). -/
namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
/-- The carrier seeds of the encode round: role starts on the lanes' turn tapes. -/
def seedsOf {n : ℕ} (B : ℕ) (b : Bucket n) (vs : Fin n → Role) : Fin n → Seed :=
  fun i => (start B (turnTape (b i)) (vs i),turnTape (b i))

/-- The encode round: physical ranks, target turn tape, carrier seeds. -/
def roundOf {n : ℕ} (B : ℕ) (b : Bucket n) (x : Ticket) (vs : Fin n → Role) : Round n :=
  ((x.2,fun j => (b j).2),turnTape x,seedsOf B b vs)

/-- The route owners of a win `(b,x)`: target owner `x.1.1`, then the lane owners `(b j).1.1`. -/
def owners {n : ℕ} (z : Bucket n × Ticket) : Fin (n+1) → Fin 64 :=
  Fin.cons z.2.1.1 fun j => (z.1 j).1.1

/-- The owner tuple packed into a single copy coordinate `< 64^(n+1)`. -/
def ownerCode {n : ℕ} (z : Bucket n × Ticket) : ℕ := (finFunctionFinEquiv (owners z)).val

theorem ownerCode_lt {n : ℕ} (z : Bucket n × Ticket) : ownerCode z < 64^(n+1) :=
  (finFunctionFinEquiv (owners z)).isLt

/-- `fc_cover`: a first-contact lane lands by date 36 when `B≤ 26`. -/
theorem fc_land {k : Fin 3} {B : ℕ} {r y : Ticket} {v : Role}
    (cf : firstContact k B r y v) (h26 : B≤ 26) : B+v.lag≤ 36 := by
  obtain ⟨w,c,l⟩ := fc_cover (k:=k) (r:=r) (y:=y) (B:=B) (by omega)
  have := cf.2.1 w c
  omega

/-- **`cf` derived.**  Every lane has a first-contact role when `B ≤ 35` (`fc_exists`, from
`fc_cover`'s generation-10 coverage with lag ≤ 10), so the encode role vector `vs` with
`cf : ∀ j, firstContact k B xt (b j) (vs j)` exists outright — a purely physical input, no
ledger choice.  (`B = t` the first deeper failure is `≤ 26 ≤ 35`.) -/
theorem fc_roles {n : ℕ} {k : Fin 3} {B : ℕ} {xt : Ticket} {b : Bucket n} (h35 : B ≤ 35) :
    ∃ vs : Fin n → Role, ∀ j, firstContact k B xt (b j) (vs j) := by
  choose vs hvs using fun j => fc_exists (k:=k) (r:=xt) (y:=b j) h35
  exact ⟨vs,hvs⟩

/-- **`ends`** for the encode round, from the terminal data `pinned36` (which
`Plan.anchor` extracts from `Event.regular`). -/
theorem ends_of_pinned {n B : ℕ} {k : Fin 3} {xt : Ticket} {b : Bucket n}
    {vs : Fin n → Role} {T : Finset (Fin n)}
    (h26 : B≤ 26) (cf : ∀ i,firstContact k B xt (b i) (vs i)) (p : Plan.pinned36 k xt b T) :
    ends (goal B (turnTape xt)) (xt.2,fun j => (b j).2) T
      (central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T) (seedsOf B b vs) := by
  obtain ⟨l,f,rows,m,pick⟩ := p
  exact ends_of_early (B:=B) (r:=(turnTape xt,fun i => turnTape (b i))) (vs:=vs) (by omega)
    (fun j _ => fc_land (cf j) h26) (fun j _ => (cf j).1)
    (fun j _ => exposes_turn (cf j).1.2.2 (cf j).1.1.2.1)
    (exposes_turn (readBitsOk xt B (46-B)).2 (by rw [(readBitsOk xt B (46-B)).1];omega))
    (fun j _ => rfl) rows m pick ⟨rfl,fun _ _ => rfl⟩ (fun j _ => ⟨rfl,fun _ _ => rfl⟩) rfl

/-- **`qualifies`** for the encode round: `offered` (§8), `hot` by the choice of `H`,
`ends` (above); `key` (the `live`-at-36 description of `K`) stays a hypothesis. -/
theorem qualifies_of_pinned {n s B q f : ℕ} {k : Fin 3} {xt : Ticket} {b : Bucket n}
    {vs : Fin n → Role} {T : Finset (Fin n)}
    (h4 : s%4=0) (hs : s≤ 36) (hB : B≤ s) (h26 : B≤ 26)
    (cf : ∀ i,firstContact k B xt (b i) (vs i)) (h : Event.regular k b xt)
    (p : Plan.pinned36 k xt b T)
    (key : ∀ j,j∈central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T ↔
      live (play (seedsOf B b vs j)) (goal B (turnTape xt)) 36=true) :
    qualifies s B q f (datesFrom s) T (central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T)
      (fun j => live (play (seedsOf B b vs j)) (goal B (turnTape xt)) s)
      (xt.2,fun j => (b j).2) (turnTape xt) (seedsOf B b vs) :=
  ⟨offered_of_event h4 hs hB (by omega) cf h,fun _ => rfl,key,ends_of_pinned h26 cf p⟩

/-- **`allEvent`** for the encode round: the team `(T,K)` of the anchor must be in `D`. -/
theorem allEvent_of_event {n s B q f : ℕ} {k : Fin 3} {xt : Ticket} {b : Bucket n}
    {vs : Fin n → Role} (D : Finset (Teams n))
    (h4 : s%4=0) (hs : s≤ 36) (hB : B≤ s) (h26 : B≤ 26)
    (cf : ∀ i,firstContact k B xt (b i) (vs i)) (h : Event.regular k b xt)
    (dom : ∀ T,Plan.pinned36 k xt b T → ∃ e∈D,e.all=T ∧
      e.live=central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T)
    (key : ∀ T,Plan.pinned36 k xt b T → ∀ j,
      (j∈central (play ∘ seedsOf B b vs) (goal B (turnTape xt)) 36 T ↔
        live (play (seedsOf B b vs j)) (goal B (turnTape xt)) 36=true)) :
    allEvent D s B q f (datesFrom s) (fun j => live (play (seedsOf B b vs j)) (goal B (turnTape xt)) s)
      (roundOf B b xt vs) := by
  obtain ⟨T,_,p⟩ := Plan.anchor h
  obtain ⟨e,m,ea,el⟩ := dom T p
  refine ⟨e,m,?_⟩
  rw [ea,el]
  exact qualifies_of_pinned h4 hs hB h26 cf h p (key T p)

/-- **`fits`** for the encode round `⟨i,(roundOf …,c)⟩`. -/
theorem fits_of_event {J : Type} [Fintype J] {n s q f : ℕ} {k : Fin 3} {xt : Ticket}
    {b : Bucket n} {vs : Fin n → Role}
    (S : J → Fin n → Finset Seed) (D : J → Finset (Teams n)) (H : J → Fin n → Bool)
    (B : J → ℕ) (i : J) (cBase : ℕ)
    (h4 : s%4=0) (hs : s≤ 36) (hB : B i≤ s) (h26 : B i≤ 26)
    (cf : ∀ j,firstContact k (B i) xt (b j) (vs j)) (h : Event.regular k b xt)
    (hot : H i=fun j => live (play (seedsOf (B i) b vs j)) (goal (B i) (turnTape xt)) s)
    (dom : ∀ T,Plan.pinned36 k xt b T → ∃ e∈D i,e.all=T ∧
      e.live=central (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) 36 T)
    (key : ∀ T,Plan.pinned36 k xt b T → ∀ j,
      (j∈central (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) 36 T ↔
        live (play (seedsOf (B i) b vs j)) (goal (B i) (turnTape xt)) 36=true))
    (pool : ∀ j,seedsOf (B i) b vs j∈S i j) (hcn : cBase< n) :
    (⟨i,(roundOf (B i) b xt vs,cBase+n*ownerCode (b,xt))⟩ : Σ _ : J,Round n × ℕ) ∈
      Forest.Physical.CarrierBridge.entries S (fun i z => allEvent (D i) s (B i) q f (datesFrom s) (H i) z)
        (fun _ => n*64^(n+1)) := by
  have ev : allEvent (D i) s (B i) q f (datesFrom s) (H i) (roundOf (B i) b xt vs) := by
    rw [hot]
    exact allEvent_of_event (D i) h4 hs hB h26 cf h dom key
  unfold Forest.Physical.CarrierBridge.entries Forest.Physical.CarrierBridge.possible
  simp only [Finset.mem_sigma,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,
    Finset.mem_range,Fintype.mem_piFinset,true_and]
  refine ⟨⟨pool,ev⟩,?_⟩
  have hd : ownerCode (b,xt)+1≤ 64^(n+1) := ownerCode_lt (b,xt)
  have hmul := Nat.mul_le_mul (le_refl n) hd
  have hexp : n*(ownerCode (b,xt)+1)=n*ownerCode (b,xt)+n := by ring
  omega

/-- `turnTape` determines the turn word of the route. -/
theorem turnTape_inj {x y : Ticket} (e : turnTape x=turnTape y) : x.1.2=y.1.2 := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  by_cases l : j< 46
  · have g := congrFun e ⟨45-j,by omega⟩
    simp only [turnTape,Event.turn] at g
    rw [show 45-(45-j)=j by omega] at g
    exact g
  · have hx := x.1.2.isLt
    have hy := y.1.2.isLt
    have p : 2^46≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]

/-- The encode round determines everything but the route owners `·.1.1`. -/
theorem round_inj {n B : ℕ} {b b' : Bucket n} {x x' : Ticket} {vs vs' : Fin n → Role}
    (e : roundOf B b x vs=roundOf B b' x' vs') (o : x.1.1=x'.1.1)
    (ob : ∀ j,(b j).1.1=(b' j).1.1) : b=b' ∧ x=x' := by
  simp only [roundOf,Prod.mk.injEq] at e
  obtain ⟨⟨r1,r2⟩,t,s⟩ := e
  have sj := fun j => congrArg Prod.snd (congrFun s j)
  refine ⟨funext fun j => ?_,?_⟩
  · exact Prod.ext (Prod.ext (ob j) (turnTape_inj (x:=b j) (y:=b' j) (sj j))) (congrFun r2 j)
  · exact Prod.ext (Prod.ext o (turnTape_inj t)) r1

/-- **`one`**: with the owner class folded into the copy index as `cBase + n·ownerCode`
(lane copy `cBase < n`), the encode map is injective OUTRIGHT — no owner hypothesis.  The
copy coordinate recovers `ownerCode` (base-`n` quotient), hence the owner tuple (`ownerCode`
is injective via `finFunctionFinEquiv`), which is exactly what `round_inj` needs. -/
theorem encode_injOn {J : Type} {n B : ℕ} {W : Set (Bucket n × Ticket)}
    (idx : Bucket n × Ticket → J) (cBase : Bucket n × Ticket → ℕ)
    (vs : Bucket n → Ticket → Fin n → Role)
    (hcn : ∀ z∈W,cBase z< n) :
    Set.InjOn (fun z => (⟨idx z,(roundOf B z.1 z.2 (vs z.1 z.2),cBase z+n*ownerCode z)⟩ :
      Σ _ : J,Round n × ℕ)) W := by
  intro z hz z' hz' e
  obtain ⟨i,q⟩ := Sigma.mk.inj_iff.mp e
  obtain ⟨r,c⟩ := Prod.mk.inj (eq_of_heq q)
  have hp : 0< n := lt_of_le_of_lt (Nat.zero_le _) (hcn z hz)
  have oc : ownerCode z=ownerCode z' := by
    have d1 : (cBase z+n*ownerCode z)/n=ownerCode z := by
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (hcn z hz),Nat.zero_add]
    have d2 : (cBase z'+n*ownerCode z')/n=ownerCode z' := by
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (hcn z' hz'),Nat.zero_add]
    rw [←d1,←d2,c]
  have ow : owners z=owners z' := finFunctionFinEquiv.injective (Fin.ext oc)
  have o : z.2.1.1=z'.2.1.1 := by have := congrFun ow 0; simpa [owners] using this
  have ob : ∀ j,(z.1 j).1.1=(z'.1 j).1.1 := fun j => by
    have := congrFun ow j.succ; simpa [owners] using this
  obtain ⟨u,v⟩ := round_inj r o ob
  exact Prod.ext u v

#print axioms fc_land
#print axioms fc_roles
#print axioms ends_of_pinned
#print axioms qualifies_of_pinned
#print axioms allEvent_of_event
#print axioms fits_of_event
#print axioms turnTape_inj
#print axioms round_inj
#print axioms encode_injOn

end Coins.Account.CarrierEncode

/-! ## 10. Owner-class cancellation in `CarrierBridge.price`.

Folding the `Fin 64^(n+1)` owner tuple into the copy index (`copies i := n·64^(n+1)`, §9)
multiplies `price` by `64^(n+1)`, which cancels against the `64^(n+1)` factor of
`card Ticket · card (Bucket n) = (64·2^46·255^15)^(n+1)`, leaving the per-shape price
normalized against the owner-free space `(2^46·255^15)^(n+1)`.  Owner-independence of
`rate i` is not needed: `copies` is a constant function `n·64^(n+1)`; `rate`/`S`/`P` read
only the round, which carries no owner (`roundOf` has no `·.1.1`), so the price is literally
`64^(n+1)` times the old per-shape price. -/
namespace Forest.Physical.CarrierBridge

/-- The owner d.o.f. `Fin 64^(n+1)` sit inside `card Ticket · card (Bucket n)`: it equals
`64^(n+1) · (2^46·255^15)^(n+1)`, the owner factor times the owner-free space.  (Uses only
`card Ticket` / `card (Bucket n)`, both of which resolve a `Fintype` in the real closure; it
never mentions `card Tape`, which does NOT resolve a fresh `Fintype Tape` instance there.) -/
theorem owner_card (n : ℕ) :
    (Fintype.card Ticket : ℚ) * Fintype.card (Bucket n) = 64^(n+1) * (2^46*255^15)^(n+1) := by
  have hT : (Fintype.card Ticket : ℚ) = 64 * (2^46*255^15) := by
    simp only [Ticket, Route, Rank, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hB : (Fintype.card (Bucket n) : ℚ) = (64*(2^46*255^15))^n := by
    have hc : Fintype.card (Bucket n) = Fintype.card Ticket ^ n := by
      simp [Bucket, Fintype.card_fun]
    rw [hc, Nat.cast_pow, hT]
  rw [hT, hB, ← pow_succ', mul_pow]

/-- Folding the owner tuple into the copy index scales `price` by exactly `64^(n+1)` (the copy
count goes `n ↦ n·64^(n+1)`; `DrawRanks`/`Tape`/`Ticket`/`Bucket` cards are untouched).  With
`owner_card`, that `64^(n+1)` is the owner factor inside `card Ticket · card (Bucket n)`, so
the per-shape price divided by the owner-free `(2^46·255^15)^(n+1)` is unchanged.  Stated as
two `price`s to avoid a fresh `Fintype.card Tape` (which has no instance at the Fits scope). -/
theorem price_cancel {J : Type} [Fintype J] (k : Fin 3) (n : ℕ) (rate : J → ℚ) :
    price k n n (fun _ => n*64^(n+1)) rate = 64^(n+1) * price k n n (fun _ => n) rate := by
  have key : ∀ D T : ℚ, (∑ i : J,rate i * D * T * ((n*64^(n+1):ℕ):ℚ))
      = (64:ℚ)^(n+1) * ∑ i : J,rate i * D * T * (n:ℚ) := by
    intro D T
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  simp only [price]
  rw [key]
  ring

#print axioms owner_card
#print axioms price_cancel
end Forest.Physical.CarrierBridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
