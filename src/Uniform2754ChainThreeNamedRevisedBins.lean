import Uniform2754ChainThreeNamedRevisedRolling
import Uniform2754ChainThreeNamedQuotient

/-!
New module (no old counterpart). R6b of the revised named chain: `namedBins`,
`namedQuotientBins`, `NamedPool`, `NamedBook` and `byNamedBooks` of NamedBins/NamedQuotient on
the revised operator with the named cut, through `Named.rrollingCut`
(`docs/reduction/ThreeQuiet2752.md`; `docs/reduction/ThreeGridChanges.md` §4, §6). These are cost
accounting lemmas for the revised credit chain. This is a partial-block quote, named apart from
`tripleRows`: `byRBooks` bounds `totalCost tripleRows` only through the per-load excess
hypothesis `bound`, as `byNamedBooks` does.

* `datesCons`: `datesFrom s = s :: datesFrom (s+4)` below 36.
* `rcutRate`: `namedRate` with `scale (census a) · cutTable L (cutCount cut Nm a) s (census a)`
  in place of `rescale (rolled L) s a`.
* `rBins`, `rQuotientBins`: the bin bounds at the revised operator. The step at `s` uses
  `Supplies` of `binTable n (W s)` (`suppliesOf`) and `L s = (binTable n (W s)).step s` (by
  definition). Later dates use `racceptsOf`, which needs `Supplies` and `covers`
  (`canonicalCovers`, SuffixBound:300).
* `RPool`, `RPool.ok`, `RPool.price`, `RPool.paid`, `RBook`, `RBook.paid`, `rCell`, `rExcess`,
  `byRBooks`: the named pools, books and projection with `RPool.ok` in place of `NamedPool.ok`.
  In a book at date `j` the cut flag is `decide (remaining j = 0)`.

Hypotheses. `RPool.ok` is `cold`, `certs`, `Named.Quiet s` at `s` (which gives `excl` through
`Named.excludedOf`), `Quiet (s+4)` when the cut flag is set, and `rfnn`. ThreeQuiet2752 proves
`Quiet s` for every aligned start, and `Quiet (s+4)` only when `remaining j = 0`. That is why
the flag is `remaining j = 0`. With the flag unset the price uses `cutTable L 0 s`, which is
`rrolled L s` (`cutZero`). The premises are jointly satisfiable: with no named labels every
named premise is vacuous.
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
open CarrierSupply CarrierRolled CarrierAccept SuffixBound

theorem datesCons (h4 : s%4=0) (hs : s < 36) : datesFrom s = s :: datesFrom (s+4) := by
  rw [datesFrom,datesFrom,show (36-s)/4 = (36-(s+4))/4 + 1 by omega,datesRun]

/-- `namedRate` at the revised operator with the named cut at `s`. -/
def rcutRate (Nm : Finset (Fin n)) (Rf : Tape → Fin n → Lane → ℚ) (d : Tape → Fin n → ℚ)
    (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) (H : Fin n → Bool) (s : ℕ)
    (L : ℕ → Rolling.Step) (cut : Bool) :=
  avg (fun t => ∑ a ∈ startSet H,
    Named.opening Nm (Rf t) (d t) (S t) (C t) s a *
      ((Colors.scale (census a):ℚ) * cutTable L (cutCount cut Nm a) s (census a)))

/-- The paid side of one support family, at the revised operator with the named cut. -/
theorem rFamily (h4 : s%4=0) (hs : s ≤ 28) (hB : B ≤ 44)
    (S : Tape → Fin n → Finset Seed) (H : Fin n → Bool)
    (C : Tape → Fin n → Account) (acc_ok : ∀ t i,stable (S t i))
    (acc_inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (acc_initial : ∀ t i,ready (goal B t) s (S t i) (C t i))
    (acc_hot : ∀ t i,(C t i).hot=H i)
    (d : Tape → Fin n → ℚ) (lim : ∀ t, Limits s (S t) (C t) (d t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (Nm : Finset (Fin n)) (Rf : Tape → Fin n → Lane → ℚ)
    (cold : ∀ i∈Nm,H i = false)
    (certs : ∀ t,∀ i∈Nm,∀ p : Lane,p ≠ .none → p ≠ .a → p ≠ .centered →
      FirstUse (goal B t) (S t i) s (earliest s p) (Rf t i p))
    (quiet0 : Named.Quiet s B q f (datesFrom s) g M H S C Nm s)
    (rfnn : ∀ t,∀ i∈Nm,∀ p,0 ≤ Rf t i p)
    (cut : Bool) (quiet4 : cut = true → Named.Quiet s B q f (datesFrom s) g M H S C Nm (s+4)) :
    wholeMean' S (fun r => Masks.ind (allEvent univ s B q f (datesFrom s) H r)) ≤
      rcutRate Nm Rf d S C H s (fun b => (binTable n (W b)).step b) cut := by
  let L := fun b => (binTable n (W b)).step b
  have e := datesCons h4 (by omega)
  rw [e] at bound quiet0 quiet4 ⊢
  have dd : ∀ x∈datesFrom (s+4),x ≤ 28 ∨ x = 32 := by
    intro x m
    have := datesFromMem (s:=s+4) (by omega) (by omega) m
    omega
  have accept : ∀ x∈datesFrom (s+4),raccepts (n:=n) g q f x M (L x) := fun x m =>
    racceptsOf (suppliesOf (bound x (List.mem_cons_of_mem _ m)))
      (canonicalCovers (fun b => binTable n (W b)) x _ (List.mem_singleton_self _))
  have atEnd : ∀ t : Teams n,t.cost endTariff ≤ rescale (rrolled L) 36 t.final :=
    tariffEnd (rrolledGood L) (fun k h _ => by
      rw [rrolledEnd L (le_refl 36),←rolledEnd L]
      exact rolledPay L k h)
  have dates : calendar s (s :: datesFrom (s+4)) := e ▸ calendarFrom h4 (by omega)
  exact Named.rrollingCut (E:=endTariff) (L:=L) (Φ:=binTable n (W s)) hB dates hs
    wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    acc_ok acc_inv H C acc_initial acc_hot lim g M cold certs quiet0 rfnn cut quiet4
    (suppliesOf (bound s List.mem_cons_self)) rfl atEnd dd accept (startSet H) (startMem H)

/-- **rBins**: `namedBins` at the revised operator with the named cut. -/
theorem rBins (h4 : s%4=0) (hs : s ≤ 28) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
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
    (quiet0 : ∀ a,Named.Quiet s B q f (datesFrom s) g M (H a) (S a) (C a) (Nm a) s)
    (rfnn : ∀ a t,∀ i∈Nm a,∀ p,0 ≤ Rf a t i p) (cut : Bool)
    (quiet4 : ∀ a,cut = true → Named.Quiet s B q f (datesFrom s) g M (H a) (S a) (C a) (Nm a) (s+4)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, rcutRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
        (fun b => (binTable n (W b)).step b) cut * Fintype.card Tape * (O i).card) /
        Fintype.card Ticket) / Fintype.card (Bucket n) :=
  frontPrice (q:=q) (f:=f) h4 (by omega) hB h26 hj P S H O
    (fun i => rcutRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
      (fun b => (binTable n (W b)).step b) cut) suf cover
    (fun i => rFamily h4 hs (by omega) (S i) (H i) (C i) (acc.ok i) (acc.inv i) (acc.initial i)
      (acc.hot i) (d i) (lim i) wave g M W bound (Nm i) (Rf i) (cold i) (certs i) (quiet0 i)
      (rfnn i) cut (quiet4 i))

/-- **rQuotientBins**: `namedQuotientBins` at the revised operator with the named cut. -/
theorem rQuotientBins (h4 : s%4=0) (hs : s ≤ 28) (hj : j < s)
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
    (quiet0 : ∀ a,Named.Quiet s 0 q f (datesFrom s) g M (H a) (S a) (C a) (Nm a) s)
    (rfnn : ∀ a t,∀ i∈Nm a,∀ p,0 ≤ Rf a t i p) (cut : Bool)
    (quiet4 : ∀ a,cut = true → Named.Quiet s 0 q f (datesFrom s) g M (H a) (S a) (C a) (Nm a) (s+4)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, rcutRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
        (fun b => (binTable n (W b)).step b) cut * Fintype.card Tape * (O i).card) /
        Fintype.card Ticket) / Fintype.card (Bucket n) :=
  quotientPrice (q:=q) (f:=f) h4 (by omega) hj P S H O
    (fun i => rcutRate (Nm i) (Rf i) (d i) (S i) (C i) (H i) s
      (fun b => (binTable n (W b)).step b) cut) suf cover
    (fun i => rFamily h4 hs (by omega) (S i) (H i) (C i) (acc.ok i) (acc.inv i) (acc.initial i)
      (acc.hot i) (d i) (lim i) wave g M W bound (Nm i) (Rf i) (cold i) (certs i) (quiet0 i)
      (rfnn i) cut (quiet4 i))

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

/-- The hypotheses `rQuotientBins` asks of a named pool at cut `s` with cut flag `cut`. -/
def RPool.ok (p : NamedPool n) (g q f : ℕ) (M : Policies) (s : ℕ) (cut : Bool) : Prop :=
  (∀ i∈p.named,p.hot i = false) ∧
  (∀ t,∀ i∈p.named,∀ l : Coins.Account.Lane,l ≠ .none → l ≠ .a → l ≠ .centered →
    Coins.FirstUse (Coins.goal 0 t) (p.seeds t i) s (Coins.Account.earliest s l) (p.firstPrice t i l)) ∧
  Named.Quiet s 0 q f (datesFrom s) g M p.hot p.seeds p.initial p.named s ∧
  (cut = true → Named.Quiet s 0 q f (datesFrom s) g M p.hot p.seeds p.initial p.named (s+4)) ∧
  (∀ t,∀ i∈p.named,∀ l,0 ≤ p.firstPrice t i l)

/-- `NamedPool.namedPrice` at the revised operator with the named cut. -/
def RPool.price (p : NamedPool n) (k : Fin 3) (s : ℕ) (W : Price) (cut : Bool) :=
  Load.unitCap k *
    (rcutRate p.named p.firstPrice p.density p.seeds p.initial p.hot s
      (fun b => (binTable n (W b)).step b) cut *
      Fintype.card Directions * p.codes.card / Fintype.card Ticket) / Fintype.card (Bucket n)

variable {q f g : ℕ} {M : Policies} {W : Price}

/-- `NamedPool.namedPaid` at the revised operator with the named cut. -/
theorem RPool.paid (p : NamedPool n) (hj : j.val ≤ 27) (ok : p.valid (alignedStart j))
    (wave : WaveCap n q f)
    (bound : ∀ d∈datesFrom (alignedStart j), BinBound (n:=n) g q f d M (W d)) (cut : Bool)
    (nm : RPool.ok p g q f M (alignedStart j) cut) :
    occurrenceCost (rowEvent (p.event k j)) k n ≤ RPool.price p k (alignedStart j) W cut := by
  obtain ⟨lo,hi,four,_⟩ := alignedBounds hj
  have h := rQuotientBins (k:=k) (s:=alignedStart j) (n:=n) four hi lo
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
    (fun _ => nm.2.2.1) (fun _ => nm.2.2.2.2) cut (fun _ => nm.2.2.2.1)
  simpa only [Fintype.sum_unique,RPool.price] using h

/-- The cut flag of a book at date `j`: `remaining j = 0`. -/
def cutFlag (j : Fin 44) : Bool := decide (remaining j = 0)

/-- `NamedBook` with `RPool.ok`. -/
structure RBook (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) where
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
  named : ∀ a l, RPool.ok (p a l) g q f policy (alignedStart j) (cutFlag j)

variable {i : Fin 25} {hj : j.val ≤ 27}

def RBook.price (c : RBook i j k hj s) :=
  ∑ a : Atom (i.val+4), cost j s hj k a *
    ∑ l, c.w a l * RPool.price (c.p a l) k (alignedStart j) c.table (cutFlag j)

theorem RBook.paid (c : RBook i j k hj s) :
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
  rw [Fintype.sum_sigma,RBook.price]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (RPool.paid (c.p a l) hj (c.valid a l) c.wave c.bins (cutFlag j) (c.named a l)) (ok ⟨a,l⟩)

/-- One revised book per active load, date, width and triple shape. -/
abbrev RBooks := ∀ i : Fin 25, ∀ j : Fin 44, ∀ k : Fin 3, ∀ h : active j k,
  ∀ s : Fin 3, RBook i j k h.1.2 s

def rCell (C : RBooks) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, (C i j k h s).price)

def rExcess (C : RBooks) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (rCell C i j k h - tripleCell i j k) else 0

/-- `byNamedBooks` with revised books. -/
theorem byRBooks (C : RBooks)
    (bound : ∀ i, (∑ j, ∑ k, rExcess C i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byProjection
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold projectedExcess rExcess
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
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.datesCons
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.rFamily
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.rBins
#print axioms Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.rQuotientBins
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.RPool.paid
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.RBook.paid
#print axioms Ordinary2754.Triple.Repair.Lag.Physical.Three.Grant.Project.byRBooks
