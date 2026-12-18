import Uniform2754HighLoadCarrierTapeChain
import Uniform2754HighLoadCarrierClosePaid
import Uniform2754ChainRepairRotated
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

/-! Tape-indexed carrier price chain: primed copies of `rateOf`, `paidOne`, `paidOf`
(Uniform2754HighLoadCarrierPaid.lean), `paidRolled` (…Rolled.lean), `paidBins` (…Supply.lean)
and `paidClose` (…ClosePaid.lean), with seed pools `S : Tape → Fin n → Finset Seed`
(or `J → Tape → Fin n → Finset Seed`).  Each statement is textually parallel to its original;
`S`/`ok`/`inv`/`initial`/`wholeMean'`/`rateOf'` are the only changes.  The price side goes
through `rollingPrice'` (Uniform2754HighLoadCarrierTapeChain.lean) and reuses the pool-free
supporting lemmas of the originals unchanged.

This file also provides the start accounts that discharge `Accounts'` modulo one external
`Sparse` bound: the site pool `sitePool B s t h = {x | live (play x) (goal B t) s = h}`
(`ok`, `inv`, non-emptiness for `h = true`), and a center/fresh account assignment. -/

namespace Coins.Account.CarrierTapePaid
open Rolling Colors CarrierPaid CarrierRolled CarrierAccept CarrierSupply CarrierClose
  Wide.Repair.Hybrid
variable {n : ℕ}

/-! ### The site pool and its rotation/tape invariances -/

/-- `live` is site equality at the date (any date); proof copied from
Uniform2754HighLoadCarrierKey.lean:63-66. -/
theorem live_iff (a w : Contacts.Path) (s : ℕ) :
    Coins.Account.live a w s = true ↔ a.site s = w.site s := by
  unfold Coins.Account.live
  exact Reentry.sameCenter a w s 0

/-- `live` depends on the two lanes only through their sites at the date. -/
theorem live_congr {a a' w w' : Contacts.Path} {s : ℕ} (ea : a.site s = a'.site s)
    (ew : w.site s = w'.site s) :
    Coins.Account.live a w s = Coins.Account.live a' w' s := by
  rw [Bool.eq_iff_iff, live_iff, live_iff, ea, ew]

/-- The lanes whose carrier is live (`= h`) against the goal `goal B t` at the offered start
`s`. -/
def sitePool (B s : ℕ) (t : Tape) (h : Bool) : Finset Seed :=
  @Finset.filter Seed (fun x => Coins.Account.live (play x) (goal B t) s = h)
    (fun x => Bool.decEq _ h) univ

theorem mem_sitePool {B s : ℕ} {t : Tape} {h : Bool} {x : Seed} :
    x ∈ sitePool B s t h ↔ Coins.Account.live (play x) (goal B t) s = h := by
  rw [sitePool, mem_filter]
  exact and_iff_right (mem_univ _)

/-- **`ok`.**  `sitePool` is rotation-stable: rotating a seed's end bits does not move its site
at a date `≤ 44` (`sameSeed`). -/
theorem sitePool_stable (B : ℕ) {s : ℕ} (hs : s ≤ 44) (t : Tape) (h : Bool) :
    Coins.stable (sitePool B s t h) := fun x hx b =>
  mem_sitePool.mpr ((live_congr ((Coins.sameSeed x b).1 s hs) rfl).trans (mem_sitePool.mp hx))

/-- **`inv`.**  `sitePool` is invariant under the bonus shift of the tape, from `sameGoal`
(needs `B ≤ 44`) at a date `≤ 44`. -/
theorem sitePool_inv (B : ℕ) {s : ℕ} (hB : B ≤ 44) (hs : s ≤ 44) (b : Bonus n) (t : Tape)
    (h : Bool) : sitePool B s (Coins.shift b t) h = sitePool B s t h := by
  have e : (goal B (Coins.shift b t)).site s = (goal B t).site s :=
    (Coins.sameGoal (B := B) t (Coins.fstBits b.1) hB).1 s hs
  ext x
  rw [mem_sitePool, mem_sitePool, live_congr (a := play x) (a' := play x) rfl e]

/-- **Non-emptiness at `h = true`.**  The seed `((goal B t).site 0, t)` plays to `goal B t`,
so it is live. -/
theorem sitePool_true_nonempty (B s : ℕ) (t : Tape) :
    Finset.Nonempty (sitePool B s t true) :=
  ⟨((goal B t).site 0, t),
    mem_sitePool.mpr ((live_iff (play ((goal B t).site 0, t)) (goal B t) s).mpr rfl)⟩

/-! ### The tape-indexed price chain -/

/-- Tape-indexed `rateOf`. -/
def rateOf' (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) (H : Fin n → Bool)
    (s : ℕ) (T : ℕ → Table) : ℚ :=
  avg (fun t => ∑ a∈startSet H,starter (S t) (C t) s a * rescale T s a)

/-- `paidOne` with tape-indexed pools (through `rollingPrice'`). -/
theorem paidOne' {T : ℕ → Table} {L : ℕ → Rolling.Step} {S : Tape → Fin n → Finset Seed}
    {s B q f : ℕ} (h : B ≤ 44) (h4 : s%4=0) (hs : s ≤ 36)
    (hq : n ≤ q) (vr : Wave.valid q f) (D : Finset (Teams n)) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) (nn : ∀ d,good (T d))
    (pay : ∀ k h,k+h ≤ n → table8 k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h))
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d∈datesFrom s,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a) :
    wholeMean' S (fun z => Contacts.Masks.ind (allEvent D s B q f (datesFrom s) H z)) ≤
      rateOf' S C H s T :=
  rollingPrice' (E:=endTariff) (T:=T) (L:=L) h (calendarFrom h4 hs) hq vr D
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _) ok inv H C initial hot g M
    nn (tariffEnd nn pay) accept step (startSet H) (startMem H)

/-- `paidOf` with tape-indexed pools. -/
theorem paidOf' {p : ℕ} {J : Type} {T : ℕ → Table} {L : ℕ → Rolling.Step} {s q f : ℕ}
    (S : J → Tape → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i t l,stable (S i t l))
    (inv : ∀ i (b : Bonus p) t,S i (Coins.shift b t)=S i t)
    (initial : ∀ i t l,ready (goal (B i) t) s (S i t l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies) (nn : ∀ d,good (T d))
    (pay : ∀ k h,k+h ≤ p → table8 k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h))
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=p) g q f d M (L d))
    (step : ∀ d∈datesFrom s,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a) (i : J) :
    wholeMean' (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf' (S i) (C i) (H i) s T :=
  paidOne' (h i) h4 hs hq vr (D i) (ok i) (inv i) (H i) (C i) (initial i) (hot i) g M nn pay accept step

/-- `paidRolled` with tape-indexed pools. -/
theorem paidRolled' {p : ℕ} {J : Type} {L : ℕ → Rolling.Step} {s q f : ℕ}
    (S : J → Tape → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i t l,stable (S i t l))
    (inv : ∀ i (b : Bonus p) t,S i (Coins.shift b t)=S i t)
    (initial : ∀ i t l,ready (goal (B i) t) s (S i t l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies)
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=p) g q f d M (L d)) (i : J) :
    wholeMean' (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf' (S i) (C i) (H i) s (rolled L) :=
  paidOf' (T:=rolled L) S D H C B h h4 hs hq vr ok inv initial hot g M (rolledGood L)
    (fun k h _ => rolledPay L k h) accept (rolledSteps L h4 hs) i

/-- `paidBins` with tape-indexed pools.  The accept/supply layer (`accept_of_menu`,
`canonicalCovers`, `suppliesOf`) is pool-free, so it is reused unchanged. -/
theorem paidBins' {p : ℕ} {J : Type} {s q f : ℕ}
    (S : J → Tape → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i ≤ 44) (h4 : s%4=0) (hs : s ≤ 36) (hq : p ≤ q) (vr : Wave.valid q f)
    (ok : ∀ i t l,stable (S i t l))
    (inv : ∀ i (b : Bonus p) t,S i (Coins.shift b t)=S i t)
    (initial : ∀ i t l,ready (goal (B i) t) s (S i t l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies) (W : ℕ → Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s,BinBound (n:=p) g q f d M (W d)) (i : J) :
    wholeMean' (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf' (S i) (C i) (H i) s (rolled fun d => (binTable p (W d)).step d) :=
  paidRolled' S D H C B h h4 hs hq vr ok inv initial hot g M
    (accept_of_menu (canonicalMenu fun d => binTable p (W d)) (fun d => binTable p (W d))
      (fun _ _ => List.mem_singleton_self _)
      (fun d _ => canonicalCovers (fun d => binTable p (W d)) d)
      (fun d m => suppliesOf (bound d m))) i

/-! ### The `Accounts'` bundle and the start accounts -/

/-- **External (start accounts, tape-indexed).**  Rotation-stable, shift-invariant seed pools,
accounts `ready` for every target tape at the offered start `s`, and hot flags equal to the
shape's hot vector.  Primed `Accounts` (Uniform2754HighLoadCarrierClosePaid.lean) with the new
`inv` field. -/
structure Accounts' {J : Type} (n s B : ℕ) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (C : J → Tape → Fin n → Account) : Prop where
  ok : ∀ i t l,stable (S i t l)
  inv : ∀ i (b : Bonus n) t,S i (Coins.shift b t)=S i t
  initial : ∀ i t l,ready (goal B t) s (S i t l) (C i t l)
  hot : ∀ i t l,(C i t l).hot=H i l

/-- `paidBins'` for one depth `B ≤ 26`, with `h` derived and the external inputs bundled.
Primed `paidClose`. -/
theorem paidClose' {n : ℕ} {J : Type} {s q f B : ℕ}
    (S : J → Tape → Fin n → Finset Seed) (D : J → Finset (Teams n)) (H : J → Fin n → Bool)
    (C : J → Tape → Fin n → Account)
    (hB : B ≤ 26) (h4 : s%4=0) (hs : s ≤ 36) (wave : WaveCap n q f)
    (acc : Accounts' n s B S H C)
    (g : ℕ) (M : Policies) (W : ℕ → Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s,BinBound (n:=n) g q f d M (W d)) (i : J) :
    wholeMean' (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s B q f (datesFrom s) (H i) z)) ≤
      rateOf' (S i) (C i) (H i) s (rolled fun d => (binTable n (W d)).step d) :=
  paidBins' S D H C (fun _ => B) (fun _ => by omega) h4 hs wave.hq wave.vr acc.ok acc.inv
    acc.initial acc.hot g M W bound i

/-- The start account on a lane: a center account on the hot lanes (`h = true`), a fresh account
otherwise. -/
def siteAccount (B s : ℕ) (Mc : ℚ) (h : Bool) : Account :=
  if h then ordinary (Credit.center Mc) else ordinary Credit.fresh

theorem siteAccount_hot (B s : ℕ) (Mc : ℚ) (h : Bool) : (siteAccount B s Mc h).hot = h := by
  cases h <;> rfl

/-- **The start accounts discharge `Accounts'` from one external `Sparse` bound.**  Pools are
`sitePool B s t (H i l)`; the account of a hot lane is a center account priced at `Mc i t`,
whose `ready` reduces (at every target tape) to the sparse bound on `sitePool B s t true`.
Cold lanes take a fresh account (`ready` holds unconditionally). -/
theorem siteAccounts {J : Type} (n s B : ℕ) (hB : B ≤ 44) (hs : s ≤ 44) (H : J → Fin n → Bool)
    (Mc : J → Tape → ℚ)
    (sparse : ∀ i t l,H i l = true → Sparse play blank (sitePool B s t true) s (Mc i t)) :
    Accounts' n s B (fun i t l => sitePool B s t (H i l)) H
      (fun i t l => siteAccount B s (Mc i t) (H i l)) where
  ok := fun i t l => sitePool_stable B hs t (H i l)
  inv := fun i b t => funext fun l => sitePool_inv B hB hs b t (H i l)
  hot := fun i _ l => siteAccount_hot B s _ (H i l)
  initial := by
    intro i t l U sub
    cases he : H i l with
    | true =>
      rw [he] at sub
      simp only [siteAccount, if_true]
      refine ⟨sparseMono play (sparse i t l he) sub le_rfl, fun x hx => ?_⟩
      have hx' := sub hx
      rw [mem_sitePool] at hx'
      exact (live_iff (play x) (goal B t) s).mp hx'
    | false =>
      simp only [siteAccount, if_false]
      trivial

#print axioms paidClose'
#print axioms sitePool_stable
#print axioms sitePool_inv
#print axioms sitePool_true_nonempty
#print axioms siteAccounts
end Coins.Account.CarrierTapePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
