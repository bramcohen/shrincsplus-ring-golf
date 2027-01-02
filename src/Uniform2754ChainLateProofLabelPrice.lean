import Uniform2754ChainLateProofTrafficCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
section
section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

structure Signal where
  active : Bool
  direct : Bool
  sib : Bool
  pair : Bool → Bool
  ending : Bool
  deriving DecidableEq, Fintype

def signal (k : Fin 3) (x y : Ticket) (r t : ℕ) : Signal where
  active := decide (t < r)
  direct := decide (t < r ∧ ∃ bit, directObservation (Event.path k x) (Event.path k y) t bit)
  sib := decide (t < r ∧ (Event.path k y).site (t+1) = Sibling (Event.path k x) t)
  pair o := decide (t < r ∧ (Event.path k y).site t =
    Reentry.pairSite ((Event.path k x).site t) ((Event.path k x).dir (t-1)) o)
  ending := decide (r = t+1 ∧ ¬together k x y t)

variable {B : Type} [Fintype B] [DecidableEq B]

def signalTally (h : B → ℕ) (f : B → Bool) := ∑ v, if f v then h v else 0

theorem signalTallyEq (g : Fin n → B) (f : B → Bool) :
    signalTally (freq g) f = (univ.filter fun i => f (g i) = true).card := by
  unfold signalTally
  have eq := sum_fiberwise_of_maps_to (fun i (_ : i ∈ (univ : Finset (Fin n))) => mem_univ (g i))
    (fun i => if f (g i) then 1 else (0 : ℕ))
  have z : (univ.filter fun i => f (g i) = true).card =
      ∑ i, if f (g i) then 1 else (0 : ℕ) := by simp
  rw [z, ← eq]
  apply sum_congr rfl
  intro v _
  symm
  calc
    _ = ∑ _i ∈ univ.filter (fun i => g i = v), if f v then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by cases h : f v <;> simp [freq]

def readTraffic (h : B → ℕ) (s : B → Signal) : Traffic where
  active := signalTally h (fun b => (s b).active)
  single := 0 < signalTally h (fun b => (s b).direct)
  sibling := 0 < signalTally h (fun b => (s b).sib)
  pair o := 0 < signalTally h (fun b => (s b).pair o)
  stops := signalTally h (fun b => (s b).ending)

theorem readTrafficEq (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ)
    (g : Fin n → B) (s : B → Signal)
    (m : ∀ i, s (g i) = signal k x (y i) (r i) t) :
    readTraffic (freq g) s = traffic k x y r t := by
  simp only [readTraffic,traffic,ending,signalTallyEq,m,signal,decide_eq_true_eq,
    card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

open Single
open _root_.Alias29.CDF
#print axioms readTrafficEq
theorem typeProduct (g : Fin n → B) (f : B → ℚ) :
    (∏ i, f (g i)) = ∏ v, f v ^ freq g v := by
  rw [← prod_fiberwise_of_maps_to (fun i _ => mem_univ (g i)) (fun i => f (g i))]
  apply prod_congr rfl
  intro v _
  unfold freq
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def slotByType (j : ℕ) (h : B → ℕ) (q : Fin 11 → B → Choice) (b : Fin 11) (d : Mask) :=
  if 4*b.val ≤ j then
    avg fun a => ∑ z : Masks.Mask, orientation (fixedMask (j-4*b.val) d) z *
      ∏ v, stripAt b (j-4*b.val) (q b v) a z ^ h v
  else 1

theorem readSlot {y : Bucket n} {r : Fin n → ℕ} {q : Fin 11 → Fin n → Choice}
    (g : Fin n → B) (Q : Fin 11 → B → Choice)
    (m : matchesRow k x y r j q)
    (m' : matchesRow k x y r j (fun b i => Q b (g i))) :
    oneSlotCost j q = slotByType j (freq g) Q := by
  funext b d
  unfold oneSlotCost slotByType
  split
  · rename_i hb
    have e : digitCost b (j-4*b.val) d (q b) =
        digitCost b (j-4*b.val) d (fun i => Q b (g i)) := by
      rw [← averageTest,← averageTest]
      apply congrArg avg
      funext z
      apply congrArg Masks.ind
      apply propext
      unfold ShortMask
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have e : hitAt b (q b) z i ↔ hitAt b (fun l => Q b (g l)) z i := by
        unfold hitAt
        apply exists_congr
        intro l
        rw [← m b i (by omega) l, m' b i (by omega) l]
      rw [e]
    rw [e]
    unfold digitCost
    apply congrArg avg
    funext a
    apply sum_congr rfl
    intro z _
    exact congrArg (fun t : ℚ => orientation (fixedMask (j-4*b.val) d) z * t)
      (typeProduct g (fun v => stripAt b (j-4*b.val) (Q b v) a z))
  · rfl

#print axioms readSlot
end

section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {B : Type} [Fintype B] [DecidableEq B]

def chargedTypes (h : B → ℕ) (f : B → ℚ) :=
  univ.filter (fun v => 0 < h v ∧ 1 < f v)

def paidBlocks (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :=
  (chargedTypes h f).image (fun v => (r v-1)/4)

def topFactor (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) (b : ℕ) :=
  (insert 1 (((chargedTypes h f).filter (fun v => (r v-1)/4 = b)).image f)).max'
    (insert_nonempty _ _)

def feeByType (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :=
  (∏ v, f v ^ h v) / ∏ b ∈ paidBlocks h f r, topFactor h f r b

theorem chargedIff (g : Fin n → B) (f : B → ℚ) (v : B) :
    v ∈ chargedTypes (freq g) f ↔ (∃ i, g i = v) ∧ 1 < f v := by
  simp [chargedTypes,freq,card_pos,Finset.Nonempty]

theorem readFee {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s) :
    netCharge k x y j r s = feeByType (freq g) f R := by
  unfold netCharge feeByType
  rw [← typeProduct]
  congr 1
  · exact prod_congr rfl fun i _ => (hf i).symm
  have good (i) (hi : i ∈ s) : g i ∈ chargedTypes (freq g) f :=
    (chargedIff g f _).mpr ⟨⟨i,rfl⟩,by rw [hf]; exact hs.1 i hi⟩
  refine prod_bij (fun i _ => (r i-1)/4) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_image.mpr ⟨g i,good i hi,by rw [hr]⟩
  · exact fun _ hi _ hz e => hs.2.1 hi hz e
  · intro b hb
    obtain ⟨v,m,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨i,rfl⟩,p⟩ := (chargedIff g f v).mp m
    rw [hf] at p
    obtain ⟨a,ha,eq,_⟩ := hs.2.2 i p
    exact ⟨a,ha,by rw [hr];exact eq⟩
  · intro i hi
    unfold topFactor
    apply le_antisymm
    · apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨g i,mem_filter.mpr ⟨good i hi,by rw [hr]⟩,hf i⟩)
    · apply max'_le
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact (hs.1 i hi).le
      obtain ⟨v,m,rfl⟩ := mem_image.mp hz
      obtain ⟨c,e⟩ := mem_filter.mp m
      obtain ⟨⟨l,rfl⟩,p⟩ := (chargedIff g f v).mp c
      rw [hf] at p ⊢
      rw [hr] at e
      obtain ⟨a,ha,eq,le⟩ := hs.2.2 l p
      have id : a = i := hs.2.1 ha hi (eq.trans e)
      exact id ▸ le

#print axioms readFee
end

variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {B : Type} [Fintype B] [DecidableEq B]

def windowCount (h : B → ℕ) (R : B → ℕ) (l u : ℕ) :=
  signalTally h fun v => decide (l < R v ∧ R v ≤ u)

theorem windowEq {r : Fin n → ℕ} (g : Fin n → B) (R : B → ℕ)
    (hr : ∀ i, R (g i) = r i) (l u : ℕ) :
    windowCount (freq g) R l u = (period r l u).card := by
  simp only [windowCount,signalTallyEq,period,decide_eq_true_eq,hr]

def blockFlags (h : B → ℕ) (f : B → ℚ) (R : B → ℕ) (l u : ℕ) :=
  ((paidBlocks h f R).filter (fun b => l ≤ 4*b ∧ 4*b < u)).card

theorem flagEq {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s)
    (l u : ℕ) (hl : l%4=0) (hu : u%4=0) :
    (s ∩ period r l u).card = blockFlags (freq g) f R l u := by
  have pos (i) (hi : i ∈ s) : 0 < r i := by
    have z := hs.1 i hi
    by_contra! h
    have eq : r i = 0 := by omega
    simp [eq,rawFactor] at z
  unfold blockFlags
  refine card_bij (fun i _ => (r i-1)/4) ?_ ?_ ?_
  · intro i hi
    obtain ⟨m,a⟩ := mem_inter.mp hi
    have e := (mem_filter.mp a).2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g i,?_,by rw [hr]⟩,by omega⟩
    exact (chargedIff g f _).mpr ⟨⟨i,rfl⟩,by rw [hf]; exact hs.1 i m⟩
  · exact fun _ hi _ hz e => hs.2.1 (mem_inter.mp hi).1 (mem_inter.mp hz).1 e
  · intro b hb
    obtain ⟨m,rangeB⟩ := mem_filter.mp hb
    obtain ⟨v,c,e⟩ := mem_image.mp m
    obtain ⟨⟨i,rfl⟩,p⟩ := (chargedIff g f v).mp c
    rw [hf] at p
    rw [hr] at e
    obtain ⟨a,ha,eq,_⟩ := hs.2.2 i p
    have pa := pos a ha
    exact ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,eq.trans e⟩

def profileByType (n j : ℕ) (h : B → ℕ) (f : B → ℚ) (R : B → ℕ) :=
  let b := j-j%4
  let w := windowCount h R b (j+1)
  packed n (w+windowCount h R (b-4) b+windowCount h R (b-8) (b-4)+
    if j%4<2 then windowCount h R (b-12) (b-8) else 0)
    ((if w>0 then 1 else 0)+blockFlags h f R (b-4) b+blockFlags h f R (b-8) (b-4))
    (if j%4=0 then blockFlags h f R (b-12) (b-8) else 0)

theorem readProfile {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s) :
    runProfile j r s = profileByType n j (freq g) f R := by
  let b := j-j%4
  have w := flagEq g f R hf hr hs
  simp only [runProfile,profileByType,windowEq g R hr]
  rw [w (b-4) b (by unfold b;omega) (by unfold b;omega),
    w (b-8) (b-4) (by unfold b;omega) (by unfold b;omega),
    w (b-12) (b-8) (by unfold b;omega) (by unfold b;omega)]

#print axioms readProfile
end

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
