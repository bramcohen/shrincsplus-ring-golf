import Uniform2754ChainOrderedProofSingleGuard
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

namespace Close
def lateReady (a : Fin n) :=
  a ∈ v.R → v.d a = 0 ∨ 2049 < (1+(v.d a).natAbs)*2^(44-v.r a)

theorem lateExcluded {y : Ticket} (past : SamePast k j x y) (h : j ≤ 43)
    (a : Fin n) (real : v.H a (b a))
    (center : (Event.path k (b a)).site 44=(Event.path k y).site 44) :
    lateReady v a := by
  intro m
  obtain ⟨pos,top,lo,hi⟩ := v.valid a m
  have f := v.site a m _ real
  simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at f
  have su {d : ℤ} (init : Geometry.same d
        (((Event.path k (b a)).site (v.r a)).val-((Event.path k x).site (v.r a)).val : ℤ))
        (mot : d≠0) : 2049 < (1+d.natAbs)*2^(44-v.r a) := by
    rw [←past.sites (v.r a) top] at init
    have g := physicalGap (Event.tapes k b) (Event.path k y) (v.r a) (44-v.r a) a init
    rw [Nat.add_sub_of_le (show v.r a≤44 by omega)] at g
    change Geometry.gap d _ (((Event.path k (b a)).site 44).val-((Event.path k y).site 44).val : ℤ) at g
    rw [center,sub_self] at g
    exact gapZero g mot
  by_cases u : v.d a=0
  · exact Or.inl u
  right
  split at f
  · simpa using su (d:= -v.d a) (by unfold Geometry.same;omega) (by omega)
  exact su f.symm u
#print axioms lateExcluded


def sectors (xs : List (Cover.Mark (Fin n))) :=
  ((owners xs ∪ v.C)ᶜ).powerset.filter fun L => ∀ i ∈ L,lateReady v i

theorem limitSectors (hi : j<44) (xs : List (Cover.Mark (Fin n))) (f : Bucket n → ℚ) :
    (∑ a ∈ Fintype.piFinset (populationBatch v xs), f a) =
      ∑ L ∈ sectors v xs,∑ a ∈ Fintype.piFinset (partitioned v xs L),f a := by
  rw [unfoldBatches]
  symm
  apply sum_subset (filter_subset _ _)
  intro L hL no
  apply sum_eq_zero
  intro a ha
  exfalso
  apply no
  refine mem_filter.mpr ⟨hL,fun i m => ?_⟩
  have out := mem_compl.mp (mem_powerset.mp hL m)
  rw [mem_union,not_or] at out
  have y := Fintype.mem_piFinset.mp ha i
  simp only [partitioned,if_neg out.1,if_neg out.2,groupAt,mem_filter,takeTicket,
    decide_eq_true m,decide_eq_true_eq] at y
  exact lateExcluded v (b:=a) (y:=x) ⟨rfl,rfl,fun _ _ => rfl⟩ (by omega) i y.1 y.2

def closeInvoice (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) :=
  ∑ L ∈ sectors v xs,
    (∏ i,mass v xs L i)*tabs (color v xs z L) (charge (p:=p) v xs z L)

theorem reduceGuard {z : Cover.Mark (Fin n)} {b' : Bucket n} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (gen : generated v b') :
    shortBatch (populationBatch v xs) k x ≤ closeInvoice (p:=p) v xs z := by
  let F := forecast k x p z
  let s := (Event.path k x).site 44
  let cost := fun a : Bucket n => PhysicalRanks.fraction s (fun i => F i (a i))
  refine le_trans (b:=∑ a ∈ Fintype.piFinset (populationBatch v xs),cost a) ?_ ?_
  · apply sum_le_sum
    intro a ha
    unfold shortGuard cost PhysicalRanks.fraction Masks.pass
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (by unfold PhysicalRanks.uniform; positivity)
    exact indicMono fun hit => moved v e lo stop a ha c hit
  rw [limitSectors v p.isLt]
  exact sum_le_sum fun L _ => guardInvoice (combined (perLabel v e lo stop gen L))

def unscaled (xs : List (Cover.Mark (Fin n))) (L : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ owners xs then 1 else if i ∈ v.C then 1 else if i ∈ L then pointRate (begins v i) else 1

theorem massEq (L : Finset (Fin n)) (i : Fin n) :
    mass v xs L i=(batchOf (marked v xs i)).card * unscaled v xs L i := by
  by_cases h : i ∈ owners xs
  · simp only [mass,unscaled,if_pos h,mul_one]
  have unmarked : marked v xs i=v.H i := by
    funext t
    exact propext ⟨And.left,fun q => ⟨q,fun z hz eq => False.elim (h (eq ▸ owns hz))⟩⟩
  simp only [mass,unscaled,if_neg h,unmarked]

def scaledInvoice (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) :=
  ∑ L ∈ sectors v xs,
    (∏ i,unscaled v xs L i)*tabs (color v xs z L) (charge (p:=p) v xs z L)

theorem scaleIdentity (v : Population k n p.val x) (z : Cover.Mark (Fin n)) :
    closeInvoice (p:=p) v xs z / Fintype.card (Bucket n) =
      probability (Reentry.Uniform2754.HighSource.history (marked v xs)) * scaledInvoice (p:=p) v xs z := by
  rw [closeInvoice,scaledInvoice,←massFraction,sum_div,mul_sum]
  refine sum_congr rfl fun L _ => ?_
  simp_rw [massEq]
  rw [prod_mul_distrib]
  ring

theorem scaledNN (v : Population k n p.val x) (z : Cover.Mark (Fin n)) :
    0 ≤ scaledInvoice (p:=p) v xs z := by
  refine sum_nonneg fun L _ => mul_nonneg (prod_nonneg fun i _ => ?_) (sum_nonneg fun S _ => ?_)
  · unfold unscaled pointRate
    split_ifs <;> positivity
  refine mul_nonneg (prod_nonneg fun i _ => ?_) ?_
  · unfold charge pointRate guardUnits endRate
    split_ifs <;> positivity
  unfold quote merged
  positivity

def guardFee (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  match xs.getLast? with
  | none => 0
  | some z =>
    Reentry.Uniform2754.HighSource.sizeFactor xs.length * (∏ i ∈ owners xs, v.unit i) *
      scaledInvoice (p:=p) v xs z

theorem reduced {b' : Bucket n} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (ne : xs ≠ []) (real : Reentry.Uniform2754.HighSource.history v.H b) (gen : generated v b') :
    shortBatch (populationBatch v xs) k x / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H)*guardFee (p:=p) v xs := by
  have stop := List.getLast?_eq_some_getLast ne
  refine le_trans (div_le_div_of_nonneg_right (reduceGuard v e lo stop gen) (Nat.cast_nonneg _)) ?_
  rw [scaleIdentity,guardFee,stop]
  exact le_trans (mul_le_mul_of_nonneg_right (markedBound v (span_le _) (by unfold span;omega) real e)
    (scaledNN v _)) (le_of_eq (by ring))
#print axioms reduced
open Reentry.Partial Reentry.Paired Reentry.Uniform2754.HighSource.Return.OrbitBill
variable {y : Ticket}
def evidence (k : Fin 3) (p : Fin 44) (x : Ticket) (b : Bucket n) :=
  Reentry.Uniform2754.HighSource.LateCount.Full.prior k p.val x b ∧ ∃ xs, realization k x p.val (span p.val) b xs ∧ 3≤xs.length

theorem oldEvidence (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
    (e : evidence k p y b) : evidence k p x b := by
  have sib (i : ℕ) (hi : i ≤ p.val) : Sibling (Event.path k y) i=Sibling (Event.path k x) i := by
    have dir : (Event.path k y).dir i = (Event.path k x).dir i := by
      have h := q.sites (i+1) (by omega)
      rw [Path.follows,Path.follows,q.sites i (by omega)] at h
      exact stepChoice h
    rw [Sibling,Sibling,q.sites i (by omega),dir]
  obtain ⟨⟨hj,notD,notI,prev⟩,L,t,len⟩ := e
  rw [realization,pastFrame q] at t
  refine ⟨⟨hj,?_,?_,?_⟩,L,t,len⟩
  · simpa only [Direct,GoodSend,same,sib _ le_rfl] using notD
  · simpa only [Immediate,sib _ le_rfl] using notI
  intro t ht
  simpa only [Direct,GoodSend,Immediate,same,sib t ht.le] using prev t ht

def chooseList (k : Fin 3) (p : Fin 44) (x : Ticket) (b : Bucket n) :=
  if h : evidence k p x b then h.2.choose else []

def batches (v : Population k n p.val x) :=
  (univ.filter (fun b : Bucket n => evidence k p x b ∧
    Reentry.Uniform2754.HighSource.history v.H b)).image (chooseList k p x)


theorem closeExtract (k : Fin 3) (x : Ticket) (b : Bucket n) (c : Col) (hi : 40 ≤ p.val)
    (h : deepAt p.val k n b (finishColumn k x c)) :
    evidence k p x b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k (finishColumn k x c)) := by
  have full : whole p.val (span p.val) k n b (finishColumn k x c) :=
    ⟨h,by rw [span,min_eq_right (by omega : 45-p.val ≤ 11)];exact fullHorizon k b _ h⟩
  obtain ⟨L,t,len,_⟩ := chooseWhole k full (span_le _)
  exact ⟨oldEvidence (finishPast k x c p.isLt) (finishDigits k x c) ⟨h.2,L,t,len⟩,h.1.2⟩

def shortBill (k : Fin 3) (p : Fin 44)  (x : Ticket) (b : Bucket n) :=
  if evidence k p x b then shortGuard k x b else 0

theorem closeOuter (k : Fin 3) (n : ℕ) (hi : 40 ≤ p.val) :
    occurrenceCost (deepAt p.val) k n ≤
      Load.unitCap k * avg (fun x => avg (shortBill (n:=n) k p x)) := by
  let E := deepAt p.val k n
  let F (x : Ticket) (b : Bucket n) := Masks.ind (E b x)
  have eq : occurrenceCost (deepAt p.val) k n =
      Load.unitCap k * avg (fun x => avg (F x)) := by
    rw [Paired.swapAvg F,←avgTimes];rfl
  rw [eq,refreshEnd k]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  rw [Paired.swapAvg (fun c => F (finishColumn k x c))]
  apply avgMono
  intro b
  unfold shortBill
  split
  · rw [shortMean]
    exact avgMono fun c => indicMono fun q => (closeExtract k x b c hi q).2
  next no =>
    have zero (c : Col) : F (finishColumn k x c) b=0 := if_neg (fun q => no (closeExtract k x b c hi q).1)
    simp only [zero,avgConst,le_refl]
#print axioms closeOuter

theorem closeRegions (hn : 0<n) (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
     :
    (∑ b : Bucket n, shortBill k p y b) ≤
      ∑ H ∈ regions k hn p.isLt x, let v := representative k hn p.isLt x H
        ∑ L ∈ batches (p:=p) v, shortBatch (populationBatch v L) k y := by
  let f := fun (H : Region n) (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch (representative k hn p.isLt x H) L)
      then shortGuard k y b else 0
  have nn (H L b) : 0 ≤ f H L b := by unfold f;split;exact PhysicalRanks.fractionPos ..;exact le_rfl
  have eq (H : Region n) (L : List (Cover.Mark (Fin n))) :
      shortBatch (populationBatch (representative k hn p.isLt x H) L) k y =
      ∑ b, f H L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [eq]
  simp_rw [sum_comm (s:=batches _) (t:=univ)]
  rw [sum_comm (s:=regions _ _ _ _)]
  apply sum_le_sum
  intro b _
  unfold shortBill
  split
  next e =>
    have old := oldEvidence q same e
    obtain ⟨H,hH,hb⟩ := regionCover k hn p.isLt x b old.1
    refine le_trans ?_ (single_le_sum (f:=fun H => ∑ L ∈ batches (p:=p)
      (representative k hn p.isLt x H),f H L b) (fun _ _ => sum_nonneg fun _ _ => nn ..) hH)
    let L := chooseList k p x b
    have w : L ∈ batches (p:=p) (representative k hn p.isLt x H) :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,old,hb⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f H L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos old]
    refine Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨hb i,?_⟩
    intro u hu z
    rw [←z]
    exact (Cover.Band.Trail.after _ old.2.choose_spec.1 _ hu).1.2.2.2
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..

#print axioms closeRegions


def regionTotal (k : Fin 3) (p : Fin 44) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn p.isLt x,
    let v := representative k hn p.isLt x H
    probability (Reentry.Uniform2754.HighSource.history v.H) *
      ∑ L ∈ batches (p:=p) v,guardFee (p:=p) v L

theorem guardAt (k : Fin 3) (hn : 0<n) (lo : 40≤p.val) (x : Ticket) :
    avg (shortBill (n:=n) k p x) ≤ regionTotal k p hn x := by
  have q : SamePast k p.val x x := ⟨rfl,rfl,fun _ _ => rfl⟩
  refine le_trans (div_le_div_of_nonneg_right (closeRegions hn q rfl) (Nat.cast_nonneg _)) ?_
  rw [regionTotal,sum_div]
  refine sum_le_sum fun H hH => ?_
  dsimp only
  rw [sum_div,mul_sum]
  obtain ⟨b,_,gen⟩ := builtFrom k hn p.isLt x hH
  apply sum_le_sum
  intro L hL
  obtain ⟨a,m,rfl⟩ := mem_image.mp hL
  obtain ⟨cert,real⟩ := (mem_filter.mp m).2
  rw [chooseList,dif_pos cert]
  have ne : cert.2.choose≠[] := by
    intro eq
    have len := cert.2.choose_spec.2
    rw [eq,List.length_nil] at len
    omega
  exact reduced _ cert.2.choose_spec.1 lo ne real gen

def guardTotal (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  scale k i * (Load.unitCap k * avg (regionTotal k p (Nat.succ_pos i.val)))

theorem lastFour (k : Fin 3) (i : Fin 28) (lo : 40≤p.val) :
    direct p k i ≤ guardTotal k p i := by
  rw [←Late.last p k i lo,cell,guardTotal,show
    Load.commonPrice k i * occurrenceCost (deepAt p.val) k (i.val+1) * 10^6 * 2^20 =
      scale k i * occurrenceCost (deepAt p.val) k (i.val+1) by unfold scale;ring]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale Load.commonPrice Load.common;positivity)
  exact (closeOuter k _ lo).trans
    (mul_le_mul_of_nonneg_left (avgMono (guardAt k _ lo)) (Load.capPos _))
#print axioms lastFour

end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
