import Uniform2754ChainThreeNamedBins
import Uniform2754ChainThreeBook

/-!
New module (no old counterpart). The named opening (`docs/reduction/ThreeGridNamedAccounts.md`,
"From the local lemma to the opening fold", item 3) carried from `Named.rolling` to the projected
cover, along the route `Pool.idlePaid` / `Book.paid` / `byBooks` of `Uniform2754ChainThreeBook`.

* `namedQuotientBins`: `idleQuotientBins` with `Named.rolling` (bucket `B = 0`).
* `NamedPool`: a `Pool` with a named label set `Nm` and first-use prices `Rf` per direction.
  `NamedPool.ok` collects the hypotheses of `Named.rolling`. `namedPrice`/`namedPaid` are
  `idlePrice`/`idlePaid` with `namedRate`.
* `NamedBook`, `NamedBook.paid`, `byNamedBooks`: `Book`, `Book.paid`, `byBooks` with named pools.

Hypotheses. `NamedPool.ok` is `cold`, `certs`, `excl` (`Named.Excluded`, w8's ruling on
bramcohen/w8-accounts 5c5a96257b: Changes §4 at the retained trial) and `rfnn`. They are jointly
satisfiable: with `Nm = ∅` every one is vacuous, and then `namedPrice` is `idlePrice` and
`byNamedBooks` is `byBooks`.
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
set_option maxRecDepth 1000000
set_option Elab.async false

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- `idleQuotientBins` with `Named.rolling`. -/
theorem namedQuotientBins (h4 : s%4=0) (hs : s ≤ 36) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k 0 x (b i) (vs i)) →
      ∃ a, quotientFits k s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s 0 S H C)
    (d : J → Tape → Fin n → ℚ) (lim : ∀ i t, Limits s (S i t) (C i t) (d i t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (Nm : J → Finset (Fin n)) (Rf : J → Tape → Fin n → Lane → ℚ)
    (cold : ∀ a,∀ i∈Nm a,H a i = false)
    (certs : ∀ a t,∀ i∈Nm a,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal 0 t) (S a t i) s (earliest s p) (Rf a t i p))
    (excl : ∀ a,Named.Excluded s 0 q f (datesFrom s) g M (H a) (S a) (C a) (Nm a))
    (rfnn : ∀ a t,∀ i∈Nm a,∀ p,0 ≤ Rf a t i p) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, namedRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
        (fun b => (binTable n (W b)).step b) * Fintype.card Tape * (O i).card) /
        Fintype.card Ticket) / Fintype.card (Bucket n) := by
  let L := fun b => (binTable n (W b)).step b
  refine quotientPrice (q:=q) (f:=f) h4 hs hj P S H O
    (fun i => namedRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s L) suf cover ?_
  intro i
  have accept : ∀ b∈datesFrom s,Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (bound b m))
  exact Named.rolling (E:=endTariff) (T:=rolled L) (L:=L) (by omega : 0 ≤ 44)
    (calendarFrom h4 hs) wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    (acc.ok i) (acc.inv i) (H i) (C i) (acc.initial i) (acc.hot i) (lim i) g M
    (cold i) (certs i) (excl i) (rfnn i)
    (rolledGood L) (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h))
    accept (rolledSteps L h4 hs) (startSet (H i)) (startMem (H i))

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept

/-- A pool with named labels and their first-use prices per direction. -/
structure NamedPool (n : ℕ) extends Pool n where
  named : Finset (Fin n)
  firstPrice : Directions → Fin n → Coins.Account.Lane → ℚ

/-- The hypotheses `Named.rolling` asks of a named pool at cut `s`. -/
def NamedPool.ok (p : NamedPool n) (g q f : ℕ) (M : Policies) (s : ℕ) : Prop :=
  (∀ i∈p.named,p.hot i = false) ∧
  (∀ t,∀ i∈p.named,∀ l : Coins.Account.Lane,l ≠ .none → l ≠ .a → l ≠ .centered →
    Coins.FirstUse (Coins.goal 0 t) (p.seeds t i) s (Coins.Account.earliest s l) (p.firstPrice t i l)) ∧
  Named.Excluded s 0 q f (datesFrom s) g M p.hot p.seeds p.initial p.named ∧
  (∀ t,∀ i∈p.named,∀ l,0 ≤ p.firstPrice t i l)

/-- `Pool.idlePrice` with the named opening. -/
def NamedPool.namedPrice (p : NamedPool n) (k : Fin 3) (s : ℕ) (W : Price) :=
  Load.unitCap k *
    (namedRate p.named p.firstPrice p.density p.seeds p.initial p.hot s
      (fun b => (binTable n (W b)).step b) *
      Fintype.card Directions * p.codes.card / Fintype.card Ticket) / Fintype.card (Bucket n)

variable {q f g : ℕ} {M : Policies} {W : Price}

/-- `Pool.idlePaid` with the named opening. -/
theorem NamedPool.namedPaid (p : NamedPool n) (hj : j.val ≤ 27) (ok : p.valid (alignedStart j))
    (wave : WaveCap n q f)
    (bound : ∀ d∈datesFrom (alignedStart j), BinBound (n:=n) g q f d M (W d))
    (nm : p.ok g q f M (alignedStart j)) :
    occurrenceCost (rowEvent (p.event k j)) k n ≤ p.namedPrice k (alignedStart j) W := by
  obtain ⟨lo,hi,four,_⟩ := alignedBounds hj
  have h := namedQuotientBins (k:=k) (s:=alignedStart j) (n:=n) four (by omega) lo
    (rowEvent (p.event k j))
    (fun _ : Unit => p.seeds) (fun _ => p.hot) (fun _ => p.codes)
    (fun b x m => ((atRow _ b x).mp m).2) (by
      intro b x m vs cf
      refine ⟨(),?_⟩
      have e : seedsOf 0 b vs = physicalSeeds k b x := congrArg (fun z => z.2.2) (roundEq x b vs cf)
      unfold quotientFits
      rw [e]
      exact ((atRow _ b x).mp m).1)
    (fun _ => p.initial) ok.1 (fun _ => p.density) (fun _ => ok.2) wave g M W bound
    (fun _ => p.named) (fun _ => p.firstPrice) (fun _ => nm.1) (fun _ => nm.2.1)
    (fun _ => nm.2.2.1) (fun _ => nm.2.2.2)
  simpa only [Fintype.sum_unique,NamedPool.namedPrice] using h

/-- `Book` with named pools. -/
structure NamedBook (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) where
  rows : Atom (i.val+4) → ℕ
  p : ∀ a, Fin (rows a) → NamedPool (i.val+4+1)
  w : ∀ a, Fin (rows a) → ℚ
  positive : ∀ a l,0 ≤ w a l
  cover : ∀ b r, Reentry.Uniform2754.HighSource.suffix k (i.val+4+1) r j.val b →
    ∀ a, feasible j s k a → 0 < fraction j a.1.val a.2 → Holds j s hj (roles i) k r b a →
      1 ≤ ∑ l, w a l * Masks.ind ((p a l).contains k (alignedStart j) b r)
  valid : ∀ a l, (p a l).valid (alignedStart j)
  q : ℕ
  f : ℕ
  wave : WaveCap (i.val+4+1) q f
  g : ℕ
  policy : Policies
  table : Price
  bins : ∀ d∈datesFrom (alignedStart j), BinBound (n:=i.val+4+1) g q f d policy (table d)
  named : ∀ a l, (p a l).ok g q f policy (alignedStart j)

variable {i : Fin 25} {hj : j.val ≤ 27}

def NamedBook.price (c : NamedBook i j k hj s) :=
  ∑ a : Atom (i.val+4), cost j s hj k a *
    ∑ l, c.w a l * (c.p a l).namedPrice k (alignedStart j) c.table

theorem NamedBook.paid (c : NamedBook i j k hj s) :
    projectedPrice i j k hj s ≤ c.price := by
  let I := Σ a, Fin (c.rows a)
  let P := fun t : I => (c.p t.1 t.2).event k j
  let w := fun t : I => cost j s hj k t.1 * c.w t.1 t.2
  have ok : ∀ t, 0 ≤ w t := fun t => mul_nonneg (costNN ..) (c.positive ..)
  refine (uniformBound i hj s).trans ?_
  refine (weightedRows i hj s P w ok ?_).trans ?_
  · intro b r e
    simp only [feeAt,P,Pool.event,e,and_true]
    exact atomCover (fun a l => (c.p a l).contains k (alignedStart j) b r) c.w c.positive (c.cover b r e)
  rw [Fintype.sum_sigma,NamedBook.price]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((c.p a l).namedPaid hj (c.valid a l) c.wave c.bins (c.named a l)) (ok ⟨a,l⟩)

/-- One named book per active load, date, width and triple shape. -/
abbrev NamedBooks := ∀ i : Fin 25, ∀ j : Fin 44, ∀ k : Fin 3, ∀ h : active j k,
  ∀ s : Fin 3, NamedBook i j k h.1.2 s

def namedCell (C : NamedBooks) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, (C i j k h s).price)

def namedExcess (C : NamedBooks) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (namedCell C i j k h - tripleCell i j k) else 0

/-- `byBooks` with named books. -/
theorem byNamedBooks (C : NamedBooks)
    (bound : ∀ i, (∑ j, ∑ k, namedExcess C i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byProjection
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold projectedExcess namedExcess
  split
  next h =>
    apply max_le_max le_rfl
    apply sub_le_sub _ le_rfl
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (C i j k h s).paid) (by positivity)
    unfold weight Load.commonPrice Load.common
    positivity
  exact le_rfl

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Short2755.Primary.RootGame.Alias29.Reentry
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.namedQuotientBins
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.NamedPool.namedPaid
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.NamedBook.paid
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.byNamedBooks
