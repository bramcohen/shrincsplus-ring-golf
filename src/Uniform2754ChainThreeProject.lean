import Uniform2754CompleteFrontBins
import Uniform2754ChainThreeUniform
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

abbrev Owner := Fin 64
abbrev Directions := Coins.Tape
abbrev Data (n : ℕ) := (Owner × (Fin n → Owner)) × DrawRanks n × Directions × (Fin n → Directions)

def record (z : Ticket × Bucket n) : Data n :=
  ((z.1.1.1,fun i => (z.2 i).1.1),(z.1.2,fun i => (z.2 i).2),turnTape z.1,fun i => turnTape (z.2 i))

def root (k : Fin 3) (u : Owner) : Site :=
  ⟨u.val % Event.width k,lt_of_lt_of_le (Nat.mod_lt _ (Event.limits k).1)
    ((Event.limits k).2.trans (by decide))⟩

def offset (k : Fin 3) (u v : Owner) := normal (root k u) 0 0 (root k v)

theorem track (k : Fin 3) (r x : Ticket) (d : ℕ) (hi : d ≤ 46) :
    (Coins.through (turnTape x) (offset k r.1.1 x.1.1)).site d =
      normal ((Event.path k r).site 0) 0 d ((Event.path k x).site d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Path.follows,Path.follows (Event.path k x),normalStep _ (by omega),ih (by omega)]
    have bit : Coins.bitAt (turnTape x) d = Event.turn x d := by
      simp only [Coins.bitAt,turnTape,show 45-(45-d)=d by omega]
    exact congrArg _ bit

/-- The physical turn tape determines the whole lane. Rewinding from
its first contact recovers the difference of the original owner sites. -/
theorem startEq {v : Role} {r x : Ticket} (cf : firstContact k 0 r x v) :
    Coins.start 0 (turnTape x) v = offset k r.1.1 x.1.1 := by
  have hi := fc_land cf (by decide)
  have h := Coins.siteSame (tracks_of_contact cf.1)
    (exposes_turn cf.1.2.2 cf.1.1.2.1) le_rfl
    (show 0+v.lag ≤ 46 by omega)
  exact (Coins.travel _ (0+v.lag)).injective
    (h.trans (track k r x _ (by omega)).symm)

#print axioms startEq

def round (k : Fin 3) (z : Data n) : Coins.Round n :=
  (z.2.1,z.2.2.1,fun i => (offset k z.1.1 (z.1.2 i),z.2.2.2 i))

theorem roundEq (r : Ticket) (b : Bucket n) (vs : Fin n → Role)
    (cf : ∀ i,firstContact k 0 r (b i) (vs i)) :
    roundOf 0 b r vs = round k (record (r,b)) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => Prod.ext ?_ rfl))
  exact startEq (cf i)

#print axioms roundEq

def rowEvent {m : ℕ} (P : Bucket m → Ticket → Prop) : Occurrence :=
  fun _ n b r => if h : n=m then P (h ▸ b) r else False

theorem atRow {m : ℕ} (P : Bucket m → Ticket → Prop) (b : Bucket m) (r : Ticket) :
    rowEvent P k m b r ↔ P b r := by simp [rowEvent]

variable {I : Type} [Fintype I]

def feeAt (P : I → Bucket n → Ticket → Prop) (w : I → ℚ) (b : Bucket n) (r : Ticket) :=
  ∑ i, w i * Masks.ind (P i b r)

theorem feeMean (P : I → Bucket n → Ticket → Prop) (w : I → ℚ) (k : Fin 3) :
    Load.unitCap k * avg (fun r => avg (fun b => feeAt P w b r)) =
      ∑ i, w i * occurrenceCost (rowEvent (P i)) k n := by
  rw [Paired.swapAvg]
  simp only [feeAt,occurrenceCost,atRow,avgTimes,meanSpl]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Each row pays its weight only on the suffix. The covering inequality
can be proved separately for each original history and owner assignment. -/
theorem weightedRows (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3)
    (P : I → Bucket (i.val+4+1) → Ticket → Prop) (w : I → ℚ)
    (positive : ∀ l,0 ≤ w l)
    (cover : ∀ b r, Reentry.Uniform2754.HighSource.suffix k (i.val+4+1) r j.val b →
      historyFee j s hj (roles i) k r b ≤ feeAt P w b r) :
    uniformPrice i j k hj s ≤
      ∑ l, w l * occurrenceCost (rowEvent (P l)) k (i.val+4+1) := by
  rw [←feeMean]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine avgMono fun r => avgMono fun b => ?_
  unfold physicalFee Masks.ind
  split
  next h => rw [mul_one];exact cover b r h
  rw [mul_zero]
  exact sum_nonneg fun l _ => mul_nonneg (positive l) (by unfold Masks.ind;split <;>norm_num)

#print axioms feeMean
#print axioms weightedRows

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept

/-- One row of the weighted cover. The code set remembers joint rank
and owner conditions. The seed sets are allowed to depend on the target tape. -/
structure Pool (n : ℕ) where
  seeds : Directions → Fin n → Finset Coins.Seed
  hot : Fin n → Bool
  codes : Finset (PrefixCode n)
  initial : Directions → Fin n → Coins.Account
  density : Directions → Fin n → ℚ

abbrev Price := ℕ → Rolling.Census → CarrierAccept.Shape → ℚ

def Pool.valid (p : Pool n) (s : ℕ) :=
  Accounts' n s 0 (fun _ : Unit => p.seeds) (fun _ => p.hot) (fun _ => p.initial) ∧
    ∀ t, Limits s (p.seeds t) (p.initial t) (p.density t)

def physicalSeeds (k : Fin 3) (b : Bucket n) (r : Ticket) :=
  (round k (record (r,b))).2.2

def Pool.contains (p : Pool n) (k : Fin 3) (s : ℕ) (b : Bucket n) (r : Ticket) :=
  (∀ u, (owners (b,r), CarrierEncode.front s (drawOf (b,r)) u) ∈ p.codes) ∧
  p.hot = (fun i => live (play (physicalSeeds k b r i)) (goal 0 (turnTape r)) s) ∧
  ∀ i, physicalSeeds k b r i ∈ p.seeds (turnTape r) i

def Pool.event (p : Pool n) (k : Fin 3) (j : Fin 44) (b : Bucket n) (r : Ticket) :=
  p.contains k (alignedStart j) b r ∧ Reentry.Uniform2754.HighSource.suffix k n r j.val b

def Pool.price (p : Pool n) (k : Fin 3) (s : ℕ) (W : Price) :=
  Load.unitCap k *
    (densityRate p.density p.seeds p.initial p.hot s (fun b => (binTable n (W b)).step b) *
      Fintype.card Directions * p.codes.card / Fintype.card Ticket) / Fintype.card (Bucket n)

variable {q f g : ℕ} {M : Policies} {W : Price}

/-- Use the common rolling bound with a single row and the date-zero anchor. -/
theorem Pool.paid (p : Pool n) (hj : j.val ≤ 27) (ok : p.valid (alignedStart j))
    (wave : WaveCap n q f)
    (bound : ∀ d∈datesFrom (alignedStart j), BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost (rowEvent (p.event k j)) k n ≤ p.price k (alignedStart j) W := by
  obtain ⟨lo,hi,four,_⟩ := alignedBounds hj
  have h := frontBins (k:=k) (s:=alignedStart j) (B:=0) (n:=n) four (by omega)
    (by omega) (by decide) lo (rowEvent (p.event k j))
    (fun _ : Unit => p.seeds) (fun _ => p.hot) (fun _ => p.codes)
    (fun b x m => ((atRow _ b x).mp m).2) (by
      intro b x m vs cf
      refine ⟨(),?_⟩
      have e : seedsOf 0 b vs = physicalSeeds k b x := congrArg (fun z => z.2.2) (roundEq x b vs cf)
      unfold frontFits
      rw [e]
      exact ((atRow _ b x).mp m).1)
    (fun _ => p.initial) ok.1 (fun _ => p.density) (fun _ => ok.2) wave g M W bound
  simpa only [Fintype.sum_unique,Pool.price] using h

#print axioms Pool.paid

variable {I : Type} [Fintype I]

def poolPrice (k : Fin 3) (j : Fin 44) (p : I → Pool n) (w : I → ℚ) (W : Price) :=
  ∑ l, w l * (p l).price k (alignedStart j) W

theorem weightedPools (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3)
    (p : I → Pool (i.val+4+1)) (w : I → ℚ)
    (positive : ∀ l,0 ≤ w l)
    (cover : ∀ b r, Reentry.Uniform2754.HighSource.suffix k (i.val+4+1) r j.val b →
      historyFee j s hj (roles i) k r b ≤
        ∑ l,w l * Masks.ind ((p l).contains k (alignedStart j) b r))
    (ok : ∀ l,(p l).valid (alignedStart j)) (wave : WaveCap (i.val+4+1) q f)
    (bound : ∀ d∈datesFrom (alignedStart j), BinBound (n:=i.val+4+1) g q f d M (W d)) :
    projectedPrice i j k hj s ≤ poolPrice k j p w W := by
  refine (uniformBound i hj s).trans ?_
  refine (weightedRows i hj s (fun l => (p l).event k j) w positive ?_).trans ?_
  · intro b r h
    simpa only [feeAt,Pool.event,h,and_true] using cover b r h
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    ((p l).paid hj (ok l) wave bound) (positive l)

structure Certificate (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) where
  rows : ℕ
  p : Fin rows → Pool (i.val+4+1)
  w : Fin rows → ℚ
  positive : ∀ l,0 ≤ w l
  cover : ∀ b r, Reentry.Uniform2754.HighSource.suffix k (i.val+4+1) r j.val b →
    historyFee j s hj (roles i) k r b ≤
      ∑ l,w l * Masks.ind ((p l).contains k (alignedStart j) b r)
  valid : ∀ l,(p l).valid (alignedStart j)
  q : ℕ
  f : ℕ
  wave : WaveCap (i.val+4+1) q f
  g : ℕ
  policy : Policies
  table : Price
  bins : ∀ d∈datesFrom (alignedStart j), BinBound (n:=i.val+4+1) g q f d policy (table d)

def Certificate.cost {i : Fin 25} {hj : j.val ≤ 27} (c : Certificate i j k hj s) :=
  poolPrice k j c.p c.w c.table

theorem Certificate.paid {i : Fin 25} {hj : j.val ≤ 27} (c : Certificate i j k hj s) :
    projectedPrice i j k hj s ≤ c.cost :=
  weightedPools i hj s c.p c.w c.positive c.cover c.valid c.wave c.bins

#print axioms weightedPools
#print axioms Certificate.paid

/-- Each active load, date, width, and triple shape has its own cover. -/
abbrev Schedule := ∀ i : Fin 25, ∀ j : Fin 44, ∀ k : Fin 3, ∀ h : active j k,
  ∀ s : Fin 3, Certificate i j k h.1.2 s

def billedCell (C : Schedule) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, (C i j k h s).cost)

def billedExcess (C : Schedule) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (billedCell C i j k h - tripleCell i j k) else 0

theorem bySchedule (C : Schedule)
    (bound : ∀ i, (∑ j, ∑ k, billedExcess C i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byProjection
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold projectedExcess billedExcess
  split
  next h =>
    apply max_le_max le_rfl
    apply sub_le_sub _ le_rfl
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (C i j k h s).paid) (by positivity)
    unfold weight Load.commonPrice Load.common
    positivity
  exact le_rfl

#print axioms bySchedule

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
