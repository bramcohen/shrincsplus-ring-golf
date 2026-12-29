import Uniform2754ChainThreeNamedRolling

/-!
New module (no old counterpart). `CarrierEncode.idleRate` and `idleBins` of `CompleteIdleBins`
with the named opening (`docs/reduction/ThreeGridNamedAccounts.md`, "From the local lemma to the
opening fold", item 3, carried to the occurrence bound). `namedRate` replaces `Idle.opening` by
`Named.opening` in `idleRate`, and `namedBins` is `idleBins` with `Named.rolling` in place of
`idleRolling`; everything else is unchanged.

Per support family `a : J` the new hypotheses are those of `Named.rolling`: `cold`, `certs`,
`excl` (`Named.Excluded` at the calendar `datesFrom s`) and `rfnn`. Jointly satisfiable: with
every `Nm a = ∅` they are vacuous and `namedBins` is `idleBins`; for fresh named labels `cold`
holds and `certs`, `rfnn` hold with `Rf a t i p = (S a t i).card * 2^44` (`Coins.firstUse_card`).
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
set_option Elab.async false

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- `idleRate` with the named opening. -/
def namedRate (Nm : Finset (Fin n)) (Rf : Tape → Fin n → Lane → ℚ) (d : Tape → Fin n → ℚ)
    (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) (H : Fin n → Bool) (s : ℕ)
    (L : ℕ → Rolling.Step) :=
  avg (fun t => ∑ a ∈ startSet H,
    Named.opening Nm (Rf t) (d t) (S t) (C t) s a * rescale (rolled L) s a)

/-- **namedBins**: `idleBins` with `Named.rolling`. -/
theorem namedBins (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, frontFits B s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s B S H C)
    (d : J → Tape → Fin n → ℚ) (lim : ∀ i t, Limits s (S i t) (C i t) (d i t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (Nm : J → Finset (Fin n)) (Rf : J → Tape → Fin n → Lane → ℚ)
    (cold : ∀ a,∀ i∈Nm a,H a i = false)
    (certs : ∀ a t,∀ i∈Nm a,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S a t i) s (earliest s p) (Rf a t i p))
    (excl : ∀ a,Named.Excluded s B q f (datesFrom s) g M (H a) (S a) (C a) (Nm a))
    (rfnn : ∀ a t,∀ i∈Nm a,∀ p,0 ≤ Rf a t i p) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, namedRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
        (fun b => (binTable n (W b)).step b) * Fintype.card Tape * (O i).card) /
        Fintype.card Ticket) / Fintype.card (Bucket n) := by
  let L := fun b => (binTable n (W b)).step b
  refine frontPrice (q:=q) (f:=f) h4 hs hB h26 hj P S H O
    (fun i => namedRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s L) suf cover ?_
  intro i
  have accept : ∀ b∈datesFrom s,Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (bound b m))
  exact Named.rolling (E:=endTariff) (T:=rolled L) (L:=L) (by omega : B ≤ 44)
    (calendarFrom h4 hs) wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    (acc.ok i) (acc.inv i) (H i) (C i) (acc.initial i) (acc.hot i) (lim i) g M
    (cold i) (certs i) (excl i) (rfnn i)
    (rolledGood L) (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h))
    accept (rolledSteps L h4 hs) (startSet (H i)) (startMem (H i))

#print axioms namedBins
end Coins.Account.CarrierEncode

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
