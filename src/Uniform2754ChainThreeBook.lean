import Uniform2754ChainThreeImposed
import Uniform2754CompleteIdleQuotient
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
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept

def Pool.idlePrice (p : Pool n) (k : Fin 3) (s : ℕ) (W : Price) :=
  Load.unitCap k *
    (idleRate p.density p.seeds p.initial p.hot s (fun b => (binTable n (W b)).step b) *
      Fintype.card Directions * p.codes.card / Fintype.card Ticket) / Fintype.card (Bucket n)

variable {q f g : ℕ} {M : Policies} {W : Price}

/-- Use the common rolling bound with a single row and the date-zero anchor. -/
theorem Pool.idlePaid (p : Pool n) (hj : j.val ≤ 27) (ok : p.valid (alignedStart j))
    (wave : WaveCap n q f)
    (bound : ∀ d∈datesFrom (alignedStart j), BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost (rowEvent (p.event k j)) k n ≤ p.idlePrice k (alignedStart j) W := by
  obtain ⟨lo,hi,four,_⟩ := alignedBounds hj
  have h := idleQuotientBins (k:=k) (s:=alignedStart j) (n:=n) four (by omega) lo (rowEvent (p.event k j))
    (fun _ : Unit => p.seeds) (fun _ => p.hot) (fun _ => p.codes)
    (fun b x m => ((atRow _ b x).mp m).2) (by
      intro b x m vs cf
      refine ⟨(),?_⟩
      have e : seedsOf 0 b vs = physicalSeeds k b x := congrArg (fun z => z.2.2) (roundEq x b vs cf)
      unfold quotientFits
      rw [e]
      exact ((atRow _ b x).mp m).1)
    (fun _ => p.initial) ok.1 (fun _ => p.density) (fun _ => ok.2) wave g M W bound
  simpa only [Fintype.sum_unique,Pool.idlePrice] using h

#print axioms Pool.idlePaid


/-- One collection of weighted rows per witness. The rank code and
history can depend on the witness. The rolling menu is common. -/
structure Book (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) where
  rows : Atom (i.val+4) → ℕ
  p : ∀ a, Fin (rows a) → Pool (i.val+4+1)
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

variable {i : Fin 25} {hj : j.val ≤ 27}

def Book.price (c : Book i j k hj s) :=
  ∑ a : Atom (i.val+4), cost j s hj k a *
    ∑ l, c.w a l * (c.p a l).idlePrice k (alignedStart j) c.table

theorem Book.paid (c : Book i j k hj s) :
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
  rw [Fintype.sum_sigma,Book.price]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((c.p a l).idlePaid hj (c.valid a l) c.wave c.bins) (ok ⟨a,l⟩)

#print axioms Book.paid
/-- Each active load, date, width, and triple shape has its own cover. -/
abbrev Books := ∀ i : Fin 25, ∀ j : Fin 44, ∀ k : Fin 3, ∀ h : active j k,
  ∀ s : Fin 3, Book i j k h.1.2 s

def recordedCell (C : Books) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, (C i j k h s).price)

def recordedExcess (C : Books) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (recordedCell C i j k h - tripleCell i j k) else 0

theorem byBooks (C : Books)
    (bound : ∀ i, (∑ j, ∑ k, recordedExcess C i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byProjection
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold projectedExcess recordedExcess
  split
  next h =>
    apply max_le_max le_rfl
    apply sub_le_sub _ le_rfl
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (C i j k h s).paid) (by positivity)
    unfold weight Load.commonPrice Load.common
    positivity
  exact le_rfl

#print axioms byBooks

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
