import Uniform2754ChainRimWarmRough
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow

/-- Youngest departures cannot activate in the next word. -/
theorem planCollapse {q : ℕ} {s : Marked} {rate : ℚ} (hs : Sound s q)
    (ha : 0≤rate) (hb : rate ≤ 2) {F : ℕ → ℚ} (h : ∀ i,0≤F i) :
    planned s (q-s.base.size) rate (fun n _ _ => F n) ≤
      banded (q-s.base.lit-s.base.one) (min (q-s.base.lit-s.base.one) 2) F := by
  let C := q-s.base.size
  let B := s.base.two-s.two
  let D := s.base.three-s.three
  let t := s.two+s.three
  let N := q-s.base.lit-s.base.one
  have eq : planned s C rate (fun n _ _ => F n) =
    lift s.two 4 (lift B 2 (lift s.three 4 (lift D 2 (lift C rate F)))) 0 := by
    simp only [planned,dualScan,lift,scan,B,D,zero_add,Nat.add_assoc]
  have fit : B+(D+C) ≤ N-t ∧ t ≤ min N 2 := by
    simp only [Sound,C,B,D,t,N,Counts.size] at *
    omega
  rw [eq]
  refine le_trans (liftOrder _ (by norm_num) (liftOrder _ (by norm_num)
    (liftOrder _ (by norm_num) (liftOrder _ (by norm_num) (liftRate C ha hb h)))) _) ?_
  rw [liftPlus D C, liftSwap B s.three, liftPlus B, liftPlus s.two]
  refine le_trans (b := banded N t F) (liftOrder _ (by norm_num) (liftExtend fit.1 h) _) ?_
  have step : ∀ m, t ≤ m → m ≤ N → banded N t F ≤ banded N m F := by
    intro m lo hi
    induction m,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (bump hi h)
  exact step _ fit.2 (min_le_left ..)

def tailCost (W : Library) (q k : ℕ) (d : Fin 4) (D : EndCharges)
    (count v : ℕ) (m : Mask) :=
  ∑ w : Mask,banded (q-count) (min (q-count) 2) fun n =>
    if n<k then ∑ j ∈ range (v+n+1),peak n (fun t => D w v n t j) *
      max 0 (rough W q d count v n j m w)
    else 0

theorem shiftedCollapse {q : ℕ} {s : Marked} {rate : ℚ} (hs : Sound s q)
    (ha : 0≤rate) (hb : rate ≤ 2) {F : ℕ → ℚ} (h : ∀ i,0≤F i) :
    Offset.planned s (q-s.base.size) rate (fun n _ _ _ _ => F n) ≤
      banded (q-s.base.lit-s.base.one) (min (q-s.base.lit-s.base.one) 2) F :=
  planCollapse hs ha hb h

variable {u q k : ℕ} {d : Fin 4} {A : PairCharges} {D : EndCharges} {x : Marked}

theorem tailLimit (hu : Width u) (_h : Accounts u q A D) (hx : Sound x q)
    {p t c v z : ℕ} (c7 z7 : ℕ) (r : Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (hs : Sound (x.step v p t c z) q) (W : Library) (m : Mask) :
    close u k q D (x.step v p t c z) (PhysicalSum.ChainRim.Temperature.joint W q d x m v p t c c7 z7 z) ≤
      tailCost W q k d D (x.base.lit+p) v m := by
  apply sum_le_sum
  intro w _
  have count : q-(x.step v p t c z).base.lit-(x.step v p t c z).base.one = q-(x.base.lit+p) := by
    simp only [Marked.step,Counts.advance]
    omega
  simp only [← count]
  refine le_trans ?_ (shiftedCollapse hs (currentPos u 8) (smallCurrent hu 8)
    (F:=fun n => if n<k then ∑ j ∈ range (v+n+1),peak n (fun a => D w v n a j) *
      max 0 (rough W q d (x.base.lit+p) v n j m w) else 0) ?_)
  · apply planOrder (currentPos ..) hs
    intro n a i c8 z8 late
    split
    case isFalse => exact le_rfl
    apply sum_le_sum
    intro j hj
    have y : j ≤ v+n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_le_mul (peakUpper (fun b => D w v n b j) late.1)
      (max_le_max le_rfl (PhysicalSum.ChainRim.Temperature.roughBound hx r hv late y d W m w c7 z7 c8 z8)) (le_max_left ..) (peakNN ..)
  intro n
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (peakNN ..) (le_max_left ..)
  exact le_rfl

def roughCost (W : Library) (q k : ℕ) (d : Fin 4) (A : PairCharges)
    (D : EndCharges) (l : ℕ) :=
  ∑ m ∈ Bands.first d,banded (q-l) (min (q-l) 2) fun p =>
    if p<k then ∑ v ∈ range (l+p+1),
      peak p (fun t => A 7 m l p t v false + A 7 m l p t v true) *
        max 0 (tailCost W q k d D (l+p) v m)
    else 0

theorem coarseEnd (hu : Width u) (h : Accounts u q A D) (hx : Sound x q) (W : Library) :
    pooled u k q d A D x (PhysicalSum.ChainRim.Temperature.joint W q d) ≤ roughCost W q k d A D x.base.lit := by
  apply sum_le_sum
  intro m _
  refine le_trans ?_ (Adjusted.shiftedCollapse hx (currentPos u 7) (smallCurrent hu 7)
    (F:=fun p => if p<k then ∑ v ∈ range (x.base.lit+p+1),
      peak p (fun t => A 7 m x.base.lit p t v false + A 7 m x.base.lit p t v true) *
        max 0 (tailCost W q k d D (x.base.lit+p) v m) else 0) ?_)
  · apply planOrder (currentPos ..) hx
    intro p t c c7 z7 r
    split
    case isFalse => exact le_rfl
    apply sum_le_sum
    intro v hv
    have e := Nat.lt_succ_iff.mp (mem_range.mp hv)
    have nz (z : Bool) := (le_max_left ..).trans (h.safe 7 (by decide) m _ _ _ r.1 r.fit.2.1 v e z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (peakUpper (fun a => A 7 m x.base.lit p a v false + A 7 m x.base.lit p a v true) r.1)
        (le_max_left ..))
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ((tailLimit hu h hx c7 z7 r e
      (hx.advance r e (by decide) (fun _ => rfl)) W m).trans (le_max_right ..)) (nz false)) ?_
    by_cases y : v = x.base.lit+p
    · simp [y,h.stop]
    exact mul_le_mul_of_nonneg_left ((tailLimit hu h hx c7 z7 r e
      (hx.advance r e le_rfl (fun eq => (y eq).elim)) W m).trans (le_max_right ..)) (nz true)
  intro p
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (peakNN ..) (le_max_left ..)
  exact le_rfl

#print axioms coarseEnd

/-- Maximize over the split, retaining the exact two tag lanes. -/
def majorant (A : PairCharges) (p l n j : ℕ) :=
  peak n fun t => A (index p) ∅ l n t j false + A (index p) ∅ l n t j true

variable (u k q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
  (W : Library) (keep : ℕ → Marked → Bool)

def loose : ℕ → ℕ → ℚ
  | 0,l => max 0 (roughCost W q k d A D l)
  | p+1,l => max 0 (fallback q k l (majorant A p l) (loose p))

local notation "J" => PhysicalSum.ChainRim.Temperature.joint W q d

def fine : ℕ → Marked → ℚ
  | 0,s => pooled u k q d A D s J
  | p+1,s => ChainRim.pairedStep s q k (current u (index p)) (A (index p) ∅ s.base.lit)
    fun j n t c z =>
      let y := s.step j n t c z
      if keep p y then fine p y else loose k q d A D W p y.base.lit

def canonical : RowPlan :=
  ⟨keep, fine u k q d A D W keep, loose k q d A D W, majorant A⟩

/-- Every deterministic choice of which states to retain gives a sound bound. -/
theorem canonicalReady (hu : Width u) (h : Accounts u q A D) :
    Adjusted.Ready (canonical u k q d A D W keep) u k q A D d J := by
  constructor
  · intro p _ j
    change 0 ≤ loose k q d A D W p j
    cases p <;> rw [loose] <;> exact le_max_left ..
  · intro p _ l _ n j
    exact peakNN .. 
  · intro p _ l _ n t ht _ _ j _
    exact peakUpper (fun a => A (index p) ∅ l n a j false + A (index p) ∅ l n a j true) ht
  · intro s hs
    refine (coarseEnd (k:=k) (d:=d) hu h hs W).trans ?_
    simp only [canonical,loose]
    exact le_max_right ..
  · intro s _ _
    simp only [canonical,fine]
    exact le_rfl
  · intro p _ l _
    simp only [canonical,loose]
    exact le_max_right ..
  · intro p _ s _ _
    simp only [canonical,fine,RowPlan.step,RowPlan.read]
    exact le_rfl

#print axioms canonicalReady
