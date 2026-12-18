import Uniform2754ChainLateProofTypeProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths

structure TraceLabel where
  stop : ℕ
  fee : ℚ
  signals : ℕ → Signal
  rows : Fin 11 → Choice

def labelAt (k : Fin 3) (j : ℕ) (x y : Ticket) (r : ℕ) : TraceLabel where
  stop := r
  fee := rawFactor k x y j r
  signals := signal k x y r
  rows b := if h : r < j+1 → ¬together k x y r then
    .plain (shapeAt k x y (4*b.val) r j h).choose else .plain .dark

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

def allLabels (k : Fin 3) (j : ℕ) :=
  (univ : Finset (Ticket × Ticket × Fin (j+2))).image
    (fun z => labelAt k j z.1 z.2.1 z.2.2.val)

abbrev Label (k : Fin 3) (j : ℕ) := ↥(allLabels k j)

def imageCode {A D : Type} [Fintype A] [DecidableEq D] (f : A → D) (a : A) :
    ↥(univ.image f) := ⟨f a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩

def labelCode (k : Fin 3) (j : ℕ) (x y : Ticket) (r : ℕ) : Label k j :=
  imageCode (fun z : Ticket × Ticket × Fin (j+2) => labelAt k j z.1 z.2.1 z.2.2.val)
    (x,y,⟨r%(j+2),Nat.mod_lt r (by omega)⟩)

def groupPrice (n : ℕ) (p : Profile) (h : Label k j → ℕ) : ℚ :=
  if profileByType n j h (fun v => v.val.fee) (fun v => v.val.stop) = p then
    max 0 (feeByType h (fun v => v.val.fee) (fun v => v.val.stop) *
      table (trafficEdges (fun t => readTraffic h (fun v => v.val.signals t)) j)
        (slotByType j h (fun b v => v.val.rows b)) 0 false)
  else 0

theorem labelPrice {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (m : r ∈ endSet k x y j p) :
    trafficCost k x y j p r ≤
      groupPrice n p (freq (fun i => labelCode k j x (y i) (r i))) := by
  let g := fun i => labelCode k j x (y i) (r i)
  let f := fun v : Label k j => v.val.fee
  let R := fun v : Label k j => v.val.stop
  have h := freeCover k x y j p m
  have a := (mem_filter.mp h).2
  have ok (i) := Fintype.mem_piFinset.mp (mem_filter.mp h).1 i
  have lab (i) : (g i).val = labelAt k j x (y i) (r i) := by
    change labelAt k j x (y i) (r i % (j+2)) = _
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp (ok i)).1)]
  have hf (i) : f (g i) = rawFactor k x (y i) j (r i) := by unfold f;rw [lab];rfl
  have hr (i) : R (g i) = r i := by unfold R;rw [lab];rfl
  have e := readProfile g f R hf hr a.choose_spec.1
  have hp := e.symm.trans a.choose_spec.2
  have ht : (fun t => readTraffic (freq g) (fun v => v.val.signals t)) = traffic k x y r := by
    funext t
    apply readTrafficEq
    intro i
    rw [lab]
    rfl
  have mq : matchesRow k x y r j (fun b i => (g i).val.rows b) := by
    intro b i hi l
    have off := (mem_filter.mp (ok l)).2.2.1
    change _ = ((g l).val.rows b).run.atSlot i.val
    rw [lab]
    simp only [labelAt,dif_pos off]
    exact (shapeAt k x (y l) (4*b.val) (r l) j off).choose_spec.2 i.val i.isLt hi
  have w := readSlot g (fun b v => v.val.rows b) (freeRuns h).choose_spec mq
  rw [trafficCost,dif_pos h,groupPrice,if_pos hp,ht,
    readFee g f R hf hr a.choose_spec.1,w]
  exact le_max_right _ _

def labelRate (k : Fin 3) (j : ℕ) (x : Ticket) (v : Label k j) :=
  avg (wordMultiplicity k x j (labelCode k j x) v)

theorem groupedCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n (Label k j), groupPrice n p h * multinomialWeight n h (labelRate k j x)) := by
  apply trafficMultiset k hn hj p (labelCode k j) (fun _ => groupPrice n p)
  · intro x h
    unfold groupPrice
    split
    · exact le_max_left _ _
    · exact le_rfl
  · exact fun _ _ _ m => labelPrice m
  · exact fun _ _ => le_rfl

#print axioms groupedCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
