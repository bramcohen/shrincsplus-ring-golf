import Uniform2754ChainLateProofBundle
import Uniform2754ChainOrderedProofCohort44
import Uniform2754ChainOrderedProofCohort40
import Uniform2754ChainLateProofConvolution
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

def tableOf (h : Rich k j → ℕ) :=
  Reentry.Uniform2754.HighSource.LateCount.Full.table (trafficEdges (fun t => readTraffic h (fun v => v.1.val.signals t)) j)
    (slotByType j h (fun b v => v.1.val.rows b)) 0 false

theorem panelStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (f : Tag) (hj : j<44) (m : r∈endSet k x y j p) :
    avg (fun z => Masks.ind (jointHit k x y j r z)) ≤
      tableOf (Reentry.Uniform2754.HighSource.LateCount.Full.freq (fun i => code f k j x (y i) (r i))) := by
  let g := fun i => code f k j x (y i) (r i)
  have h := freeCover k x y j p m
  have ok (i) := Fintype.mem_piFinset.mp (mem_filter.mp h).1 i
  have lab (i) : (g i).1.val = labelAt k j x (y i) (r i) := by
    change labelAt k j x (y i) (r i % (j+2)) = _
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp (ok i)).1)]
  have ht : (fun t => readTraffic (Reentry.Uniform2754.HighSource.LateCount.Full.freq g) (fun v => v.1.val.signals t)) = traffic k x y r := by
    funext t
    apply readTrafficEq
    intro i
    rw [lab]
    rfl
  have mq : matchesRow k x y r j (fun b i => (g i).1.val.rows b) := by
    intro b i hi l
    have off := (mem_filter.mp (ok l)).2.2.1
    change _ = ((g l).1.val.rows b).run.atSlot i.val
    rw [lab]
    simp only [labelAt,dif_pos off]
    exact (shapeAt k x (y l) (4*b.val) (r l) j off).choose_spec.2 i.val i.isLt hi
  have w := readSlot g (fun b v => v.1.val.rows b) (chooseRuns m).choose_spec mq
  rw [tableOf,ht,←w]
  exact (jointRank hj m).trans (trafficTransfer _ _ _ _ _ _)
#print axioms panelStep

def offsetClass (k : Fin 3) (j : ℕ) (x : Ticket) : Tag := fun r s =>
  let A := fun d => (releaseFrame (Event.path k x) j r).atSite 0 s d
  if r=0 ∨ s=(Event.path k x).site r then 0
  else if A 1 ∨ A (-1) then 1 else if A 2 ∨ A (-2) then 2 else if A 3 ∨ A (-3) then 3 else 4

theorem offsetEq {x y : Ticket} {r : ℕ} {d : ℤ} (hr : 1≤r)
    (diff : ¬together k x y r) (lo : -4 ≤ d) (hi : d ≤ 4)
    (m : face k x y j r d) :
    (offsetClass k j x r ((Event.path k y).site r)).val=d.natAbs ∧ d≠0 := by
  have nz : d ≠ 0 := by
    intro e
    subst d
    exact diff (samePoint m (releaseFrame (Event.path k x) j r).zeroSite)
  refine ⟨?_,nz⟩
  simp only [offsetClass]
  have hNE : (Event.path k y).site r ≠ (Event.path k x).site r := diff
  have eq (i : ℤ) (l : -4 ≤ i) (u : i ≤ 4) :
      (releaseFrame (Event.path k x) j r).atSite 0 ((Event.path k y).site r) i ↔ i=d :=
    faceEq lo hi l u m
  simp only [eq 1 (by decide) (by decide),eq (-1) (by decide) (by decide),
    eq 2 (by decide) (by decide),eq (-2) (by decide) (by decide),
    eq 3 (by decide) (by decide),eq (-3) (by decide) (by decide)]
  simp only [hNE,show r≠0 by omega,or_self,if_false]
  split_ifs <;> norm_num <;> omega

theorem offsetSwap (k : Fin 3) (x y : Ticket) (u v : Vector11) (t : ℕ) (hj : j < 44)
    (ht : t≤j+1) :
    offsetClass k j (rerank k x u) t ((Event.path k (rerank k y v)).site t) =
      offsetClass k j x t ((Event.path k y).site t) := by
  have h : t ≤ 44 := by omega
  simp only [offsetClass,releaseFrame,swapSite _ _ _ t h,swapDir _ _ _ j hj]
  rfl

theorem classifyOne {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : Reentry.Uniform2754.HighSource.history v.H y) (i : Fin n) :
    let r := v.r i
    let w := (offsetClass k j x r ((Event.path k (y i)).site r)).val
    (i∈v.U ↔ r=0) ∧ (i∈v.C ↔ r≠0 ∧ w=0) ∧ (i∈v.R ↔ w≠0) ∧ (v.d i).natAbs=w := by
  obtain ⟨h,a,f,s,_,_,rfl⟩ := g
  have z : (s i).H (y i) := hit i
  simp only [recorded,mem_filter,mem_univ,true_and]
  cases e : s i with
  | unused off clear => simp [Exit.status,Exit.stopAt,Exit.offset,offsetClass]
  | follow same =>
    rw [e] at z
    have fr : frozen k (j+1) (b i) (y i) := z
    have q : (Event.path k (y i)).site (j+1)=(Event.path k x).site (j+1) :=
      (fr.1 _ le_rfl).trans same
    simp [Exit.status,Exit.stopAt,Exit.offset,offsetClass,q]
  | gone r d ok latest =>
    rw [e] at z
    have fr : frozen k r (b i) (y i) := z
    obtain ⟨l,u,lo,hi,diff,site,_⟩ := ok
    have ne : ¬together k x (y i) r := fun q => diff ((fr.1 r le_rfl).symm.trans q)
    have atR : face k x (y i) j r d := by
      unfold face
      rw [fr.1 r le_rfl]
      exact site
    obtain ⟨e,nz⟩ := offsetEq l ne lo hi atR
    simp [Exit.status,Exit.stopAt,Exit.offset,e,nz,show r≠0 by omega]
#print axioms classifyOne

variable (k : Fin 3) (hn : 0<n) (hj : j<44)
variable (B : ∀ x, Population k n j x → ℚ)

def members (x : Ticket) (y : Bucket n) := (regions k hn hj x).filter fun H => H y
def raw (x : Ticket) (y : Bucket n) := ∑ H∈members k hn hj x y, B x (representative k hn hj x H)

def priorBill (x : Ticket) :=
  ∑ H ∈ regions k hn hj x,
    let v := representative k hn hj x H
    probability (Reentry.Uniform2754.HighSource.history v.H) * B x v

theorem regrouped (x : Ticket) :
    priorBill k hn hj B x = avg (raw k hn hj B x) := by
  let f := fun (H : Region n) (y : Bucket n) => if H y then B x (representative k hn hj x H) else 0
  have eq (H : Region n) (m : H∈regions k hn hj x) :
      probability (Reentry.Uniform2754.HighSource.history (representative k hn hj x H).H) *
        B x (representative k hn hj x H) = avg (f H) := by
    rw [(represents k hn hj x m).1]
    unfold probability avg
    rw [div_mul_eq_mul_div,sum_mul]
    apply congrArg (fun z : ℚ => z / (Fintype.card (Bucket n) : ℚ))
    apply sum_congr rfl
    intro y _
    by_cases e : H y <;> simp [Masks.ind,f,e]
  unfold priorBill
  rw [sum_congr rfl eq]
  unfold raw members
  simp_rw [sum_filter]
  unfold avg
  rw [←sum_div,sum_comm]
#print axioms regrouped

def codes {j : ℕ} (F : Ticket → Tag) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) :=
  Reentry.Uniform2754.HighSource.LateCount.Full.freq (fun i => code (F x) k j x (y i) (r i))

def validPrice (F : Ticket → Tag) (P : (Rich k j → ℕ) → ℚ) :=
  ∀ x y (z : Ranks (Fin n)), ∀ H∈members k hn hj (rerank k x z.2) (rerankBucket k y z),
    B (rerank k x z.2) (representative k hn hj (rerank k x z.2) H) ≤
      P (codes (j:=j) k F x y (ends k hn hj (rerank k x z.2) H))

def finalCost {k : Fin 3} (P : (Rich k j → ℕ) → ℚ) (h : Rich k j → ℕ) :=
  max 0 (P h * tableOf h)

theorem pricePer (x : Ticket) (y : Bucket n) (F : Ticket → Tag) (P : (Rich k j → ℕ) → ℚ)
    (nn : ∀ h,0≤P h) (enough : validPrice k hn hj B F P) :
    avg (fun z : Ranks (Fin n) => raw k hn hj B (rerank k x z.2) (rerankBucket k y z)) ≤
      ∑ r∈Fintype.piFinset (fun i => choicesAt k x (y i) j),finalCost P (codes (j:=j) k F x y r) := by
  let A := Fintype.piFinset (fun i => choicesAt k x (y i) j)
  let T := A.filter fun r => ∃ p,r∈endSet k x y j p
  let f := fun (r : Fin n → ℕ) (z : Ranks (Fin n)) =>
    P (codes (j:=j) k F x y r) * Masks.ind (jointHit k x y j r z)
  refine le_trans (b:=avg (fun z => ∑ r∈T,f r z)) (avgMono ?_) ?_
  · intro z
    let X := rerank k x z.2
    let Y := rerankBucket k y z
    let U := members k hn hj X Y
    let E := ends k hn hj X
    have inj : Set.InjOn E (↑U) := by
      intro H h G g eq
      obtain ⟨u,a⟩ := mem_filter.mp (show H∈U from h)
      obtain ⟨w,b⟩ := mem_filter.mp (show G∈U from g)
      exact sameEnds k hn hj X u w a b eq
    have aux (H) (m : H∈U) : E H∈T ∧ jointHit k x y j (E H) z := by
      obtain ⟨mem,hit⟩ := mem_filter.mp m
      let p := regionLabel k hn hj X H
      have recd := assignedPlan k hn hj _ mem hit
      have geom := pathPlanOf hj recd
      obtain ⟨b,_,g⟩ := builtFrom k hn hj _ mem
      have hy : Reentry.Uniform2754.HighSource.history (representative k hn hj (rerank k x z.2) H).H (rerankBucket k y z) := by
        rw [(represents k hn hj _ mem).1]
        exact hit
      let r := ends k hn hj (rerank k x z.2) H
      have upper (i : Fin n) : r i ≤ j+1 := (geom.1 i).2.1
      have same (i : Fin n) := swapFactor k x (y i) z.2 (fun t => z.1 t i) _ hj (upper i)
      have peak := isPeak g hy
      change peakSet k (rerank k x z.2) (rerankBucket k y z) j r _ at peak
      unfold peakSet rerankBucket at peak
      simp_rw [same] at peak
      have good : r ∈ endSet k x y j p := mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (upper i)),
         ⟨_,geom⟩,_,peak,(labelByPeriod g).symm⟩

      exact ⟨mem_filter.mpr ⟨supportByLabel k x y j p good,p,good⟩,
        _,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,geom⟩,rfl⟩,_,recd.2.1,fun b _ => mem_singleton_self _⟩
    refine le_trans (b:=∑ H∈U,f (E H) z) ?_ ?_
    · refine sum_le_sum fun H m => ?_
      unfold f
      rw [Masks.ind,if_pos (aux H m).2,mul_one]
      exact enough x y z H m
    refine le_trans (b:=∑ r∈U.image E,f r z) ?_ ?_
    · rw [sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun H m => (aux H m).1)
      (fun _ _ _ => mul_nonneg (nn _) (by unfold Masks.ind;split <;> norm_num))
  · have swap : avg (fun z => ∑ r∈T,f r z) = ∑ r∈T,avg (f r) := by
      unfold avg
      rw [sum_comm,sum_div]
    rw [swap]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show T⊆A from filter_subset _ _)
      (fun _ _ _ => le_max_left _ _))
    refine sum_le_sum fun r hr => ?_
    obtain ⟨p,m⟩ := (mem_filter.mp hr).2
    unfold f
    rw [avgTimes]
    exact (mul_le_mul_of_nonneg_left (panelStep (F x) hj m) (nn _)).trans (le_max_right _ _)
#print axioms pricePer

theorem bound (F : Ticket → Tag) (P : (Rich k j → ℕ) → ℚ) (nn : ∀ h,0≤P h)
    (enough : validPrice k hn hj B F P) :
    avg (priorBill k hn hj B) ≤ avg (fun x => Reentry.Uniform2754.HighSource.LateCount.Full.convolution
      (routeRate (F x) x) (finalCost P) n 0) := by
  have e : priorBill k hn hj B = fun x => avg (raw k hn hj B x) := funext (regrouped k hn hj B)
  rw [e,averageRanks k (raw k hn hj B)]
  apply avgMono
  intro x
  have w : (routeRate (F x) x : Rich k j → ℚ) = price (F x) k j x :=
    funext fun v => (rateExact (F x) x v hj).symm
  rw [w]
  unfold price
  rw [← convolveWords,← groupedWords]
  exact avgMono fun y => pricePer k hn hj B x y F P nn enough
#print axioms bound
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

def form (k : Fin 3) (j r w s m : ℕ) : Rates :=
  let C := r≠0 ∧ w=0
  let U := r=0
  let R := w≠0
  let born := if R then r else if U then 0 else j+1
  let base : ℚ := if C then 2 else if U then 1 else dated (j+1) r (w:ℤ)
  let ready := R → w=0 ∨ 2049 < (1+w)*2^(s-r)
  let pick := if ¬C ∧ (R → cutoff s (s-(j+1)) r (w:ℤ) ≤ m)
    then base*(degreeScale k.val (j+1)/2048) else 0
  let fresh := max base (guardUnits born) / 2048
  if s=44 then
    let a := if ¬C ∧ ready then Close.pointRate born else 0
    ⟨pick,if C then Close.pointRate (j+1) else a,1+a,
      if C then 0 else (guardUnits born/2048)/(1+a)⟩
  else
    ⟨pick,if ready then 1/2^(min 11 (s-born)) else 0,
      if C then 1-1/2^(s-(j+1)) else 1, if C then (if s=36 then 1/2^8 else 0) else fresh⟩

def record (s m : ℕ) (v : Rich k j) := form k j v.1.val.stop v.2.val s m

def actualEntry (s m : ℕ) (v : Population k n j x) (i : Fin n) :=
  let R := if s=36 then rates v i else if s=40 then Fourth.Batch40.fourRates v i else Close.rates44 v i
  { R with selected := if i ∈ active v s m then v.unit i else 0 }

theorem atLabel {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : Reentry.Uniform2754.HighSource.history v.H y) (i : Fin n) (s m : ℕ)
    (range : s=36 ∨ s=40 ∨ s=44) :
    actualEntry s m v i = form k j (v.r i)
      (offsetClass k j x (v.r i) ((Event.path k (y i)).site (v.r i))).val s m := by
  obtain ⟨u,c,r,d⟩ := classifyOne g hit i
  have eq : v.d i=0 ↔ (offsetClass k j x (v.r i)
      ((Event.path k (y i)).site (v.r i))).val=0 := by omega
  rcases range with rfl|rfl|rfl <;>
    simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
      Population.base,datedRate,dated,priorFee,cutoff,premium,form,
      Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
      Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,u,c,r,d,eq]
#print axioms atLabel

def unfoldFreq {D : Type} [Fintype D] (h : D → ℕ) :=
  univ.val.bind fun i : D => Multiset.replicate (h i) i

theorem countMatches {D : Type} [Fintype D] [DecidableEq D] (g : Fin n → D) :
    unfoldFreq (Reentry.Uniform2754.HighSource.LateCount.Full.freq g) = univ.val.map g := by
  ext z
  rw [unfoldFreq,Multiset.count_bind,Multiset.count_map]
  change (∑ i, Multiset.count z (Multiset.replicate
    (Reentry.Uniform2754.HighSource.LateCount.Full.freq g i) i)) = _
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · rw [Multiset.count_replicate_self]
    change (univ.filter fun i => g i=z).card=(univ.filter fun i => z=g i).card
    simp [eq_comm]
  intro i _ ne
  rw [Multiset.count_replicate,if_neg ne]

def catalog (s m : ℕ) (h : Rich k j → ℕ) := (unfoldFreq h).map (record s m)

theorem catalogEq (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket) (y : Bucket n)
    (z : Ranks (Fin n)) (H : Region n)
    (m : H∈members k hn hj (rerank k x z.2) (rerankBucket k y z)) (s d : ℕ)
    (range : s=36 ∨ s=40 ∨ s=44) :
    let v := representative k hn hj (rerank k x z.2) H
    catalog s d (codes (j:=j) k (offsetClass k j) x y v.r) = univ.val.map (actualEntry s d v) := by
  let X := rerank k x z.2
  let Y := rerankBucket k y z
  let v := representative k hn hj X H
  obtain ⟨mem,hit⟩ := mem_filter.mp m
  obtain ⟨b,_,g⟩ := builtFrom k hn hj _ mem
  have hy : Reentry.Uniform2754.HighSource.history v.H Y := by
    unfold v
    rw [(represents k hn hj _ mem).1]
    exact hit
  have geom := pathPlanOf hj (assignedPlan k hn hj _ mem hit)
  dsimp only
  rw [catalog,codes,countMatches,Multiset.map_map]
  apply congrArg (fun a : Fin n → Rates => univ.val.map a)
  funext i
  have upper : v.r i≤j+1 := (geom.1 i).2.1
  have e := atLabel g hy i s d range
  have q := offsetSwap k x (y i) z.2 (fun t => z.1 t i) _ hj upper
  change _ = actualEntry s d v i
  rw [e]
  change form k j (v.r i%(j+2)) (offsetClass k j x (v.r i)
    ((Event.path k (y i)).site (v.r i))).val s d =
    form k j (v.r i) (offsetClass k j X (v.r i) ((Event.path k (Y i)).site (v.r i))).val s d
  rw [Nat.mod_eq_of_lt (by omega : v.r i < j+2)]
  exact congrArg (fun a : Fin 5 => form k j (v.r i) a.val s d) q.symm
#print axioms catalogEq

theorem readCount {D : Type} [Fintype D] [DecidableEq D] (h : D → ℕ) (b : D) :
    Multiset.count b (unfoldFreq h)=h b := by
  rw [unfoldFreq,Multiset.count_bind]
  change (∑ i, Multiset.count b (Multiset.replicate (h i) i)) = _
  rw [sum_eq_single_of_mem b (mem_univ _),Multiset.count_replicate_self]
  intro i _ ne
  rw [Multiset.count_replicate,if_neg ne]

theorem readStep {D : Type} [Fintype D] [DecidableEq D] (h : D → ℕ) (b : D) :
    unfoldFreq (addOne h b)=b ::ₘ unfoldFreq h := by
  ext i
  rw [readCount,Multiset.count_cons,readCount]
  simp [addOne,eq_comm,add_comm]

def post (k : Fin 3) (j s d : ℕ) (pay : Multiset Rates → ℚ) :
    FilterFold (Rich k j) Rates (Multiset Rates) where
  key := record s d
  initial := 0
  act B r := r ::ₘ B
  score := catalog s d
  price B := max 0 (pay B)
  base := by
    have h : unfoldFreq (0 : Rich k j → ℕ)=0 := by
      ext z
      rw [readCount,Multiset.count_zero];rfl
    simp [catalog,h]
  update h b := by simp [catalog,readStep]

def foldPrice (k : Fin 3) (n j s d : ℕ) (x : Ticket) (pay : Multiset Rates → ℚ) :=
  foldVal (fun v : Rich k j => v.1.val.signals) (fun b v => v.1.val.rows b) n j 0 false
    (routeRate (offsetClass k j x) x) (post k j s d pay)

def picked (s m : ℕ) (v : Population k n j x) := univ.val.map (actualEntry s m v)

theorem taken (k : Fin 3) (hn : 0<n) (hj : j<44) (s d : ℕ) (range : s=36 ∨ s=40 ∨ s=44)
    (pay : Multiset Rates → ℚ) :
    avg (priorBill k hn hj (fun _ v => pay (picked s d v))) ≤
      avg (fun x => foldPrice k n j s d x pay) := by
  let P := post k j s d pay
  have nn (h) : 0 ≤ P.out h := le_max_left _ _
  have e : validPrice k hn hj (fun _ v => pay (picked s d v)) (offsetClass k j) P.out := by
    intro x y z H m
    have q := catalogEq k hn hj x y z H m s d range
    dsimp only [FilterFold.out,P,post,picked,ends]
    rw [q]
    exact le_max_right _ _
  refine (bound k hn hj _ _ _ nn e).trans ?_
  apply avgMono
  intro x
  unfold foldPrice foldVal weightedRest
  rw [← allLabelsSum,← allLabelsSum]
  simp only [Pi.zero_apply,zero_add]
  apply sum_le_sum
  intro g _
  have a : 0 ≤ tableOf (Reentry.Uniform2754.HighSource.LateCount.Full.freq g) :=
    nonnegTable _ _ (slotNNFreq (fun b (v : Rich k j) => v.1.val.rows b) g j) _ _
  rw [finalCost,max_eq_right (mul_nonneg (nn _) a)]
  exact le_rfl
#print axioms taken

end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Census

def value (k : Fin 3) (n j s d : ℕ) (pay : Multiset Rates → ℚ) :=
  avg fun x => foldPrice k n j s d x pay

def upperValue (p : Fin 44) (k : Fin 3) (i : Fin 28) :=
  if p.val < 40 then
    ∑ m : Fin 9, if ordered p m then scale k i * (Load.unitCap k *
      (if p.val < 36 then value k (i.val+1) p.val 36 (m.val+3) (basket p m)
       else value k (i.val+1) p.val 40 (m.val+3) (Fourth.basket40 p m))) else 0
  else
    scale k i * (Load.unitCap k * ∑ d∈Icc 3 (i.val+1),
      value k (i.val+1) p.val 44 d (Close.basket44 p d))

theorem lateValue (k : Fin 3) (hn : 0<n) :
    avg (Close.aggregate44 k p hn) ≤
      ∑ d∈Icc 3 n,value k n p.val 44 d (Close.basket44 p d) := by
  let bill := fun d => priorBill k hn p.isLt (fun _ v => Close.basket44 p d (picked 44 d v))
  have eq (x : Ticket) :
      Close.aggregate44 k p hn x = ∑ d∈Icc 3 n,bill d x := by
    unfold Close.aggregate44 bill priorBill Close.allBaskets
    simp only [mul_sum]
    rw [sum_comm]
    rfl
  rw [show Close.aggregate44 k p hn = fun x => ∑ d∈Icc 3 n,bill d x from funext eq]
  refine le_trans (b:=∑ d∈Icc 3 n,avg (bill d)) ?_ ?_
  · unfold avg
    rw [sum_comm,sum_div]
  exact sum_le_sum fun d _ => taken k hn p.isLt 44 d (Or.inr (Or.inr rfl)) _

theorem directValue (k : Fin 3) (i : Fin 28) (lo : 32≤p.val) :
    Late.direct p k i ≤ upperValue p k i := by
  have nn : 0 ≤ scale k i := by unfold scale Load.commonPrice Load.common;positivity
  unfold upperValue
  split
  next hi =>
    by_cases h : p.val<36
    · refine (directOrdered k i lo h).trans ?_
      unfold totalOrdered
      refine sum_le_sum fun m _ => ?_
      rw [if_pos h]
      split
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (taken k (Nat.succ_pos i.val) p.isLt 36 (m.val+3) (Or.inl rfl) (basket p m))
          (Load.capPos _)) nn
      exact le_rfl
    refine (Fourth.direct40 k i (by omega) hi).trans ?_
    unfold Fourth.total40
    refine sum_le_sum fun m _ => ?_
    rw [if_neg h]
    split
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (taken k (Nat.succ_pos i.val) p.isLt 40 (m.val+3) (Or.inr (Or.inl rfl)) (Fourth.basket40 p m))
        (Load.capPos _)) nn
    exact le_rfl
  refine (Close.direct44 k i (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lateValue (p:=p) k (Nat.succ_pos i.val)) (Load.capPos _)) nn
#print axioms directValue
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
