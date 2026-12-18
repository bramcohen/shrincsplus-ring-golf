import Uniform2754ChainLateProofPanel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF

variable {B : Type} [Fintype B] [DecidableEq B]

def restCost (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (j : ℕ) (t : ℕ)
    (u : Bool) (h : B → ℕ) :=
  table (trafficEdges (fun i => readTraffic h (fun v => s v i)) j) (slotByType j h q) t u

def weightedRest (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j : ℕ) (t : ℕ)
    (u : Bool) (w : B → ℚ) (P : (B → ℕ) → ℚ) :=
  convolution w (fun h => P h * restCost s q j t u h) n 0

def addDemand (s : B → ℕ → Signal) (j : ℕ) (b : Fin 11) (u : Bool)
    (P : (B → ℕ) → ℚ) (d : Mask) (h : B → ℕ) := P h * maskDemand s j b u d h

omit [DecidableEq B] in
theorem unfoldRow (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (j : ℕ)
    (b : Fin 11) (u : Bool) (P : (B → ℕ) → ℚ) (h : B → ℕ) :
    P h * restCost s q j b.val u h =
    ∑ d : Mask, (addDemand s j b u P d h * restCost s q j (b.val+1) (Reentry.Paired.pending d) h) *
      slotByType j h q b d := by
  unfold restCost
  rw [tableStep]
  unfold trafficEdges
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro d _
  unfold addDemand maskDemand
  split <;> ring

theorem rollSlot (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j : ℕ)
    (b : Fin 11) (u : Bool) (w : B → ℚ) (P : (B → ℕ) → ℚ) (hb : 4*b.val ≤ j) :
    weightedRest s q n j b.val u w P =
    ∑ d : Mask, avg (fun a : Fin (Paths.radix b.val) => ∑ z : Masks.Mask,
      orientation (fixedMask (j-4*b.val) d) z *
        weightedRest s q n j (b.val+1) (Reentry.Paired.pending d)
          (fun v => w v * stripAt b (j-4*b.val) (q b v) a z) (addDemand s j b u P d)) := by
  unfold weightedRest
  let U := fun d h => addDemand s j b u P d h * restCost s q j (b.val+1) (Reentry.Paired.pending d) h
  have step (d) := peelSlot w (U d) n j q b d hb
  refine Eq.trans ?_ (sum_congr rfl (fun d _ => step d))
  simp only [← allLabelsSum,unfoldRow s q j b u P,sum_mul]
  rw [sum_comm]

#print axioms rollSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF

variable {B : Type} [Fintype B] [DecidableEq B]

theorem slotNNFreq (q : Fin 11 → B → Choice) (g : Fin n → B) (j : ℕ) (b : Fin 11) (d : Mask) :
    0 ≤ slotByType j (freq g) q b d := by
  have e : oneSlotCost j (fun b i => q b (g i)) b d = slotByType j (freq g) q b d := by
    unfold oneSlotCost slotByType
    split
    · unfold digitCost
      apply congrArg avg
      funext a
      apply sum_congr rfl
      intro z _
      exact congrArg (fun t : ℚ => orientation (fixedMask (j-4*b.val) d) z * t)
        (typeProduct g (fun v => stripAt b (j-4*b.val) (q b v) a z))
    · rfl
  rw [←e]
  exact slotNN _ _ _ _

def waived (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :=
  ∏ b ∈ paidBlocks h f r, topFactor h f r b

theorem waivedNN (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :
    0 ≤ waived h f r := by
  apply prod_nonneg
  intro b _
  unfold topFactor
  exact le_trans zero_le_one (le_max' _ _ (mem_insert_self _ _))

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

def profileWeight (n : ℕ) (p : Profile) (h : Label k j → ℕ) :=
  if profileByType n j h (fun v => v.val.fee) (fun v => v.val.stop) = p then
    1 / waived h (fun v => v.val.fee) (fun v => v.val.stop)
  else 0

theorem feePos (v : Label k j) : 0 < v.val.fee :=
  imageAll (fun z : Ticket × Ticket × Fin (j+2) => labelAt k j z.1 z.2.1 z.2.2.val)
    (fun l => 0 < l.fee) (fun z => rawPos _ _ _ _ _) v

theorem priceUnfold (p : Profile) (g : Fin n → Label k j) :
    groupPrice n p (freq g) =
      (profileWeight n p (freq g) *
        restCost (fun v => v.val.signals) (fun b v => v.val.rows b) j 0 false (freq g)) *
      ∏ v, v.val.fee ^ freq g v := by
  let h := freq g
  let f := fun v : Label k j => v.val.fee
  let r := fun v : Label k j => v.val.stop
  have a : 0 ≤ feeByType h f r :=
    div_nonneg (prod_nonneg fun v _ => pow_nonneg (feePos v).le _) (waivedNN h f r)
  let s := fun v : Label k j => v.val.signals
  let q := fun b (v : Label k j) => v.val.rows b
  have nn : 0 ≤ restCost s q j 0 false h := nonnegTable _ _ (slotNNFreq q g j) _ _
  unfold groupPrice profileWeight
  split
  · refine Eq.trans (max_eq_right (mul_nonneg a nn)) ?_
    change feeByType h f r * restCost s q j 0 false h = (1 / waived h f r * restCost s q j 0 false h) * ∏ v, f v ^ h v
    unfold feeByType waived
    ring
  · ring

theorem rollCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      weightedRest (fun v : Label k j => v.val.signals) (fun b v => v.val.rows b)
        n j 0 false (fun v => routeRate x v * v.val.fee) (profileWeight n p)) := by
  refine le_trans (convolutionCensus k hn hj p) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  unfold weightedRest
  rw [← peelFactor (routeRate x) (fun v : Label k j => v.val.fee),← allLabelsSum,← allLabelsSum]
  simp only [Pi.zero_apply,zero_add,priceUnfold]
  exact le_rfl

#print axioms rollCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000

variable {B : Type} [Fintype B] [DecidableEq B]

abbrev MarksPaid := Finset (ℕ × ℚ)

def marked (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) : MarksPaid :=
  (chargedTypes h f).image (fun v => ((r v-1)/4,f v))

def addMark (M : MarksPaid) (r : ℕ) (f : ℚ) :=
  if 1 < f then insert ((r-1)/4,f) M else M

theorem markedStep (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) (b : B) :
    marked (addOne h b) f r = addMark (marked h f r) (r b) (f b) := by
  have e : chargedTypes (addOne h b) f =
      if 1 < f b then insert b (chargedTypes h f) else chargedTypes h f := by
    ext v
    by_cases eq : b=v
    · subst v
      by_cases a : 1 < f b <;> simp [chargedTypes,addOne,a]
    · by_cases a : 1 < f b <;> simp [chargedTypes,addOne,eq,Ne.symm eq,a]
  unfold marked addMark
  rw [e]
  split
  · rw [image_insert]
  · rfl

def topMark (M : MarksPaid) (b : ℕ) :=
  (insert 1 ((M.filter (fun p => p.1=b)).image Prod.snd)).max' (insert_nonempty _ _)

def waiveMarks (M : MarksPaid) := ∏ b ∈ M.image Prod.fst, topMark M b

theorem paidMarks (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :
    (marked h f r).image Prod.fst = paidBlocks h f r := by
  rw [marked,image_image]
  rfl

theorem markFactor (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) (b : ℕ) :
    topMark (marked h f r) b = topFactor h f r b := by
  have e : ((marked h f r).filter (fun p => p.1=b)).image Prod.snd =
      ((chargedTypes h f).filter (fun v => (r v-1)/4=b)).image f := by
    ext a
    constructor
    · intro m
      obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      obtain ⟨q,u⟩ := mem_filter.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp q
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,u⟩,rfl⟩
    · intro m
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      obtain ⟨q,u⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨v,q,rfl⟩,u⟩,rfl⟩
  simp only [topMark,topFactor,e]

theorem waiveEq (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :
    waiveMarks (marked h f r) = waived h f r := by
  simp only [waiveMarks,paidMarks,markFactor,waived]

#print axioms waiveEq
#print axioms markedStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
