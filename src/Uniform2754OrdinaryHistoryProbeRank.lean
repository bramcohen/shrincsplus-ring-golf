import Uniform2754OrdinaryHistoryProbeLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option maxHeartbeats 260000

section
section
section
section
section
section
section
section
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)
theorem validOne (hj : j<44) (q : Probe) (h : selected j b q) :
    ∀ z ∈ compileProbe k j r q,allowedAtom z := by
  intro z hz
  exact validBatch k j r b {q} hj (fun t ht => by rw [mem_singleton.mp ht];exact h)
    _ (mem_biUnion.mpr ⟨q,mem_insert_of_mem (mem_singleton_self _),hz⟩)

theorem testBoost (hj : j<44) (q : Probe) (h : selected j b q) (w : ℚ) (hw : 1 ≤ w)
    (a : Ticket) :
    (if probe k j r a q then w else 1) ≤ (smooth k r (compileProbe k j r q) w).amount k a := by
  let D := compileProbe k j r q
  let y : Fin 11 → ℚ := fun i => if passesBlock k r D a i then 1 else w
  let z : ℚ := if endSafe k r D (Event.terminal k a) then 1 else w
  have low (i) : 1 ≤ y i := by unfold y;split <;> first | exact le_rfl | exact hw
  have up : 1 ≤ z := by unfold z;split <;> first | exact le_rfl | exact hw
  have pp : 1 ≤ ∏ i,y i := one_le_prod (fun i _ => low i)
  rw [smoothAmount]
  change _ ≤ (∏ i,y i)*z
  split
  · rename_i e
    by_cases l : endSafe k r D (Event.terminal k a)
    · have u : ¬∀ i,passesBlock k r D a i := by
        intro g
        obtain ⟨m,p,f⟩ := (probeHit k j r a q).mp e
        exact (smoothIff k r D j a (validOne k j r b hj q h)).mp ⟨g,l⟩ m p f
      obtain ⟨i,hi⟩ := not_forall.mp u
      apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans pp) up)
      rw [←mul_prod_erase _ y (mem_univ i),show y i=w by simp [y,hi]]
      exact le_mul_of_one_le_right (zero_le_one.trans hw) (one_le_prod fun t _ => low _)
    rw [show z=w by simp [z,l]]
    exact le_mul_of_one_le_left (zero_le_one.trans hw) pp
  exact one_le_mul_of_one_le_of_one_le pp up

def Factors.family (U : Finset Probe) (F : Probe → Factors) : Factors where
  block i x v z := ∏ q ∈ U,(F q).block i x v z
  last x y := ∏ q ∈ U,(F q).last x y

theorem Factors.familyEq (U : Finset Probe) (F : Probe → Factors) (a : Ticket) :
    (Factors.family U F).amount k a = ∏ q ∈ U,(F q).amount k a := by
  unfold Factors.amount Factors.factorsAt Factors.family
  dsimp only
  rw [prod_mul_distrib,prod_comm]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Config (j : ℕ) (b : Bool) where
  U : Finset Probe
  T : Finset Probe
  W : Probe → ℚ
  unit : ∀ q ∈ U,1 ≤ W q
  legal : ∀ q ∈ U,selected j b q
  specific : ∀ q ∈ T,selected j b q

namespace Config
variable {j : ℕ} {b : Bool} (S : Config j b) (k : Fin 3) (r : Ticket)

def earn := Factors.family S.U (fun q => smooth k r (compileProbe k j r q) (S.W q))
def fee (A : Finset Probe) := (S.earn k r).times (smooth k r (batchAtoms k j r b A) 0)

theorem priceOne (hj : j<44) (A : Finset Probe) (hA : A ⊆ S.T) (a : Ticket) :
    (S.fee k r A).amount k a = (S.earn k r).amount k a * Masks.ind (avoids k j r b a A) := by
  rw [fee,Factors.timesEq,silence k r _ j a (validBatch k j r b A hj
    (fun q hq => S.specific q (hA hq))),batchIff]

theorem pay (hj : j<44) (a : Ticket) :
    rewarded k j r b S.W S.U a ≤ (S.fee k r ∅).amount k a := by
  rw [priceOne S k r hj _ (empty_subset _) a,earn,Factors.familyEq]
  unfold rewarded
  split
  · rename_i h
    simp [Masks.ind,avoids,h]
  rename_i h
  rw [Masks.ind,if_pos (by simp [avoids,h]),mul_one]
  exact prod_le_prod (fun q hq => by split;exact zero_le_one.trans (S.unit _ hq);exact zero_le_one)
    (fun q hq => testBoost k j r b hj q (S.legal _ hq) _ (S.unit _ hq) a)

def toHybrid (hj : j<44) : Hybrid k j r b where
  U := S.U
  T := S.T
  W := S.W
  F := S.fee k r ∅
  cost := S.fee k r
  unit := S.unit
  legal := S.legal
  specific := S.specific
  localPay := S.pay k r hj
  exactFee := by
    intro A hA a
    rw [priceOne S k r hj _ hA,priceOne S k r hj _ (empty_subset _) a]
    unfold noHits avoids
    by_cases h : probe k j r a (.early j b) <;> simp [Masks.ind,h]

end Config
theorem compareConfig (k : Fin 3) (j : ℕ) (hj : j<44) (n : ℕ)
    (S : Ticket → ∀ b,Config j b) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k *
      avg (fun r => ∑ b,((S r b).toHybrid k r hj).priceAll n) := by
  rw [expandOrdinary]
  exact mul_le_mul_of_nonneg_left (avgMono fun r =>
    hybridUpper (fun b => (S r b).toHybrid k r hj) hj n) (Load.capPos k)
end

abbrev Portfolio := ∀ (_ : Fin 3) (_ : Fin 28) (j : Fin 44) (_ : Ticket) (b : Bool),Config j.val b

def published (S : Portfolio) (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else if covers j then 0 else
    Load.unitCap k *
    avg (fun r => ∑ b,((S k i j r b).toHybrid k r j.isLt).priceAll (i.val+1))

theorem configBound (S : Portfolio) (j : Fin 44) :
    tableCost (remaining j) ≤ tableCost (published S j) := by
  apply tableMono
  intro k i
  unfold remaining published
  split_ifs <;> first | exact le_rfl | skip
  exact compareConfig k j.val j.isLt _ (S k i j)

def costPortfolio (S : Portfolio) := ∑ j : Fin 44,tableCost (published S j)

theorem portfolioBound (S : Portfolio) : tableCost otherLayers ≤ costPortfolio S := by
  rw [remainingSum]
  exact sum_le_sum (fun j _ => configBound S j)

theorem pricedPortfolio (choose : Guide) (S : Portfolio) {x y : ℚ}
    (new : tableCost (keptLayers (timedComputed choose) 26) ≤ x/10^6)
    (rest : costPortfolio S ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+123/1000)/10^6 :=
  timed26 choose new ((portfolioBound S).trans rest)

def allExact : Portfolio := fun _ _ j _ b =>
  { U := ∅
    T := probes j.val b
    W := fun _ => 1
    legal := by simp
    unit := by simp
    specific := fun q h => (allProbes j.val b q).mp h }
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ)

def funded {n : ℕ} (T : Finset Probe) (a : Bucket n) := ∀ q ∈ T,collect k j r a q
def probeInvoice {n : ℕ} (T : Finset Probe) (a : Bucket n) :=
  (∏ i,G (a i)) * Masks.ind (funded k j r T a)

variable {n : ℕ}

def prepend (a : Ticket) (x : Bucket n) : Bucket (n+1) := Fin.cons a x

theorem fundStep (T : Finset Probe) (a : Ticket) (x : Bucket n) :
    funded k j r T (prepend a x) ↔
    funded k j r (T.filter fun q => ¬probe k j r a q) x := by
  simp only [funded,collect,prepend,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,mem_filter]
  constructor
  · exact fun h q e => (h q e.1).resolve_left e.2
  intro h q e
  exact or_iff_not_imp_left.mpr (fun m => h q ⟨e,m⟩)

theorem avgPrepend (F : Bucket (n+1) → ℚ) :
    avg F = avg (fun a => avg (fun x => F (prepend a x))) := by
  rw [avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => Ticket)).symm,avgProd]
  rfl

theorem allSweeps (T : Finset Probe) (n : ℕ) :
    weightedSweep k j r G n T = avg (fun a : Bucket n => probeInvoice k j r G T a) := by
  induction n generalizing T with
  | zero =>
    have h (a : Bucket 0) : funded k j r T a ↔ T=∅ := by
      constructor
      · intro e
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨i,_⟩ := e q hq
        exact Fin.elim0 i
      rintro rfl q h
      simp at h
    simp only [probeInvoice,h,Fin.prod_univ_zero,one_mul,weightedSweep,avgConst]
  | succ n ih =>
    rw [weightedSweep,avgPrepend]
    apply congrArg avg
    funext a
    rw [ih,←avgTimes]
    apply congrArg avg
    funext x
    rw [probeInvoice,probeInvoice,fundStep,Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,mul_assoc]

variable (q : Probe)
def hits (a : Bucket n) :=
  univ.filter fun i => probe k j r (a i) q
def countHits (a : Bucket n) := (hits k j r q a).card

theorem countSame (a : Bucket n) (e : Equiv.Perm (Fin n)) :
    countHits k j r q (a ∘ e) = countHits k j r q a := by
  apply card_bij (fun i _ => e i)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => e.injective h
  intro i h
  refine ⟨e.symm i,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply i⟩
  simpa only [Function.comp_apply,e.apply_symm_apply] using (mem_filter.mp h).2

theorem sameInvoice (T : Finset Probe) (a : Bucket n) (e : Equiv.Perm (Fin n)) :
    probeInvoice k j r G T (a ∘ e) = probeInvoice k j r G T a := by
  have h : funded k j r T (a ∘ e) ↔ funded k j r T a := by
    unfold funded collect
    constructor
    · intro h q t
      obtain ⟨i,v⟩ := h q t
      exact ⟨e i,v⟩
    intro h q t
    obtain ⟨i,v⟩ := h q t
    exact ⟨e.symm i,by simpa only [Function.comp_apply,e.apply_symm_apply] using v⟩
  rw [probeInvoice,probeInvoice,h]
  exact congrArg (fun z => z * _) (Equiv.prod_comp e (fun i => G (a i)))
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)

theorem addCount {n : ℕ} (x : Bucket n) (a : Ticket) (h : probe k j r a q) :
    countHits k j r q (prepend a x) = countHits k j r q x + 1 := by
  unfold countHits hits
  rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter,Fin.sum_univ_succ]
  simp [prepend,h,add_comm]

def vote {n : ℕ} (v : ℕ → ℚ) (a : Bucket n) (i : Fin n) :=
  if probe k j r (a i) q then probeInvoice k j r G T a * v (countHits k j r q a - 1) else 0

theorem voteZero {n : ℕ} (v : ℕ → ℚ) (i : Fin (n+1)) :
    avg (fun a : Bucket (n+1) => vote k j r G T q v a i) =
    avg (fun a : Bucket (n+1) => vote k j r G T q v a 0) := by
  let e := Equiv.swap i (0 : Fin (n+1))
  rw [avgCongr (Equiv.arrowCongr e (Equiv.refl Ticket))]
  apply congrArg avg
  funext a
  change vote k j r G T q v (a ∘ e) i = _
  rw [vote,vote,countSame,sameInvoice,Function.comp_apply,show e i=0 from Equiv.swap_apply_left _ _]

def adjusted (n : ℕ) (v : ℕ → ℚ) :=
  avg (fun a : Bucket n => probeInvoice k j r G T a * v (countHits k j r q a))

theorem pickPivot (n : ℕ) (v : ℕ → ℚ) :
    avg (fun a : Bucket (n+1) => ∑ i,vote k j r G T q v a i) =
    (n+1:ℚ)*avg (fun a : Ticket => if probe k j r a q then
      G a * adjusted k j r G (T.filter fun p => ¬probe k j r a p) q n v else 0) := by
  rw [avgSeries]
  rw [sum_congr rfl (fun i _ => voteZero k j r G T q v i)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply congrArg (fun t => (n+1:ℚ)*t)
  rw [avgPrepend]
  apply congrArg avg
  funext a
  by_cases h : probe k j r a q
  · rw [if_pos h,adjusted,←avgTimes]
    apply congrArg avg
    funext x
    rw [vote,if_pos (show probe k j r (prepend a x 0) q by simpa [prepend] using h),
      addCount _ _ _ _ x a h,Nat.add_sub_cancel,probeInvoice,probeInvoice,fundStep,
      Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  simp [h,vote,prepend,avgConst]
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)

def reciprocalHits (d : ℕ) : ℚ := 1 / (d+1:ℚ)

theorem shares {n : ℕ} (a : Bucket n) (hq : q ∈ T) :
    (∑ i,vote k j r G T q reciprocalHits a i) = probeInvoice k j r G T a := by
  unfold vote
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change (countHits k j r q a:ℚ) * (probeInvoice k j r G T a * _) = _
  by_cases h : funded k j r T a
  · obtain ⟨i,e⟩ := h q hq
    have pos : 0 < countHits k j r q a :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,e⟩⟩
    unfold reciprocalHits
    rw [←Nat.cast_add_one,Nat.sub_add_cancel pos,mul_left_comm,
      mul_one_div_cancel (by positivity : (countHits k j r q a:ℚ) ≠ 0),mul_one]
  simp [probeInvoice,Masks.ind,h]

theorem pivotExact (n : ℕ) (hq : q ∈ T) :
    weightedSweep k j r G (n+1) T =
    (n+1:ℚ)*avg (fun a : Ticket => if probe k j r a q then
      G a * adjusted k j r G (T.filter fun p => ¬probe k j r a p) q n reciprocalHits else 0) := by
  rw [←pickPivot,allSweeps]
  apply congrArg avg
  funext a
  exact (shares _ _ _ _ _ _ a hq).symm

def reduced (z : ℚ) (a : Ticket) :=
  G a * if probe k j r a q then z else 1

theorem powerAdjusted (n : ℕ) (z : ℚ) :
    adjusted k j r G T q n (fun m => z^m) = weightedSweep k j r (reduced k j r G q z) n T := by
  rw [allSweeps,adjusted]
  apply congrArg avg
  funext a
  unfold probeInvoice reduced countHits hits
  rw [prod_mul_distrib,←prod_filter,prod_const,mul_right_comm]
end

def discountPoint (i : Fin 9) : ℚ :=
  (![17780,91324,214309,371933,545187,713176,855634,955367,1000000] i : ℚ)/1000000
def shareWeight (i : Fin 9) : ℚ :=
  (![45358,100277,143194,168847,174137,158422,123595,73828,12346] i : ℚ)/1000000

def shareApprox (m : ℕ) := ∑ i : Fin 9,shareWeight i * discountPoint i ^ m

set_option maxHeartbeats 18000000 in
theorem nodeBound : ∀ i : Fin 28,reciprocalHits i.val ≤ shareApprox i.val ∧
    shareApprox i.val ≤ (10001/10000)*reciprocalHits i.val := by decide +kernel

theorem nodePos : ∀ i : Fin 9,0 ≤ shareWeight i ∧ 0 ≤ discountPoint i ∧ discountPoint i ≤ 1 := by
  decide +kernel
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)
def corrected (n : ℕ) :=
  ∑ i,shareWeight i * weightedSweep k j r (reduced k j r G q (discountPoint i)) n T

theorem correction (n : ℕ) :
    adjusted k j r G T q n shareApprox = corrected k j r G T q n := by
  unfold corrected
  simp_rw [←powerAdjusted,adjusted]
  simp_rw [←avgTimes,←avgSeries]
  apply congrArg avg
  funext a
  rw [shareApprox,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem shareCompare (h : ∀ a,0 ≤ G a) (n : ℕ) (hn : n < 28) :
    adjusted k j r G T q n reciprocalHits ≤ corrected k j r G T q n ∧
    corrected k j r G T q n ≤ 10001/10000 * adjusted k j r G T q n reciprocalHits := by
  rw [←correction]
  unfold adjusted
  rw [←avgTimes]
  have low (a : Bucket n) : 0 ≤ probeInvoice k j r G T a :=
    mul_nonneg (prod_nonneg (fun _ _ => h _)) (by unfold Masks.ind;split <;> norm_num)
  have u (a : Bucket n) : countHits k j r q a < 28 := by
    have f : (hits k j r q a).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    exact f.trans_lt hn
  constructor
  · apply avgMono
    intro a
    exact mul_le_mul_of_nonneg_left (nodeBound ⟨_,u a⟩).1 (low a)
  apply avgMono
  intro a
  rw [mul_left_comm _ (probeInvoice ..)]
  exact mul_le_mul_of_nonneg_left (nodeBound ⟨_,u a⟩).2 (low a)
end

variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)
def pivotCharge (n : ℕ) :=
  (n+1:ℚ) * avg (fun a : Ticket => if probe k j r a q then
    G a * corrected k j r G (T.filter fun p => ¬probe k j r a p) q n else 0)

theorem pivotEnclosure (h : ∀ a,0 ≤ G a) (n : ℕ) (hn : n<28) (hq : q ∈ T) :
    weightedSweep k j r G (n+1) T ≤ pivotCharge k j r G T q n ∧
    pivotCharge k j r G T q n ≤ 10001/10000 * weightedSweep k j r G (n+1) T := by
  rw [pivotExact k j r G T q n hq,pivotCharge]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply avgMono
    intro a
    split
    · exact mul_le_mul_of_nonneg_left (shareCompare k j r G _ q h n hn).1 (h a)
    exact le_rfl
  rw [mul_left_comm _ (n+1:ℚ),←avgTimes (10001/10000)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avgMono
  intro a
  split
  · rw [mul_left_comm _ (G a)]
    exact mul_le_mul_of_nonneg_left (shareCompare k j r G _ q h n hn).2 (h a)
  simp

def emptyFee (b : Bool) (a : Ticket) := if probe k j r a (.early j b) then (0:ℚ) else 1

theorem paidEmpty (b : Bool) (n : ℕ) :
    probeSweep k j r b n T = weightedSweep k j r (emptyFee k j r b) n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [probeSweep,weightedSweep]
    apply congrArg avg
    funext a
    rw [emptyFee,ih]
    split <;> simp
end

def reticket (a : Ticket) (u : Vector11) : Ticket :=
  (a.1,Paths.splitRanks.symm (u,(Paths.splitRanks a.2).2))

theorem reread (a : Ticket) (u : Vector11) :
    Paths.splitRanks (reticket a u).2 = (u,(Paths.splitRanks a.2).2) :=
  Paths.splitRanks.apply_symm_apply (u,(Paths.splitRanks a.2).2)

def exchangeRanks : Ticket × Vector11 ≃ Ticket × Vector11 where
  toFun y := (reticket y.1 y.2,(Paths.splitRanks y.1.2).1)
  invFun y := (reticket y.1 y.2,(Paths.splitRanks y.1.2).1)
  left_inv y := by simp only [reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv y := by simp only [reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]

theorem rankRefresh (F : Ticket → ℚ) :
    avg F = avg fun a => avg fun u => F (reticket a u) := by
  have e := avgCongr exchangeRanks (fun z => F z.1)
  rw [avgProd (A:=Ticket) (B:=Vector11),avgProd (A:=Ticket) (B:=Vector11)] at e
  have : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  simp_rw [avgConst] at e
  exact e
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
