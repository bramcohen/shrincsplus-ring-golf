import Uniform2754ChainScalarProofCenters
import Uniform2754ChainOrderedProofPaint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


def ready (a : Fin n) :=
  a ∈ v.R → v.d a = 0 ∨ 2049 < (1+(v.d a).natAbs)*2^(36-v.r a)

theorem gapZero {d : ℤ} {r : ℕ} (g : Geometry.gap d r 0) (mot : d ≠ 0) :
    2049 < (1+d.natAbs)*2^r := by
  obtain ⟨u,w,ul,uh,wl,wh,G⟩ := g
  have sz : (0:ℤ) < size r := by unfold size; positivity
  have abs : (d.natAbs:ℤ)= |d| := by simp
  by_contra! lt
  have ge : ((1:ℤ)+|d|)*size r ≤ 2049 := by
    rw [←abs]
    unfold size
    exact_mod_cast lt
  unfold Geometry.same at G
  rcases lt_or_gt_of_ne mot with l|l
  · rw [abs_of_neg l,add_mul,one_mul,neg_mul,mul_comm d] at ge
    have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) sz.le
    rw [mul_neg_one] at this
    omega
  rw [abs_of_pos l,add_mul,one_mul,mul_comm d] at ge
  have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) sz.le
  rw [mul_one] at this
  omega

theorem recentExcluded {y : Ticket} (past : SamePast k j x y) (h : j ≤ 35)
    (a : Fin n) (real : v.H a (b a))
    (center : (Event.path k (b a)).site 36=(Event.path k y).site 36) :
    ready v a := by
  intro m
  obtain ⟨pos,top,lo,hi⟩ := v.valid a m
  have f := v.site a m _ real
  simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at f
  have su {d : ℤ} (init : Geometry.same d
        (((Event.path k (b a)).site (v.r a)).val-((Event.path k x).site (v.r a)).val : ℤ))
        (mot : d≠0) : 2049 < (1+d.natAbs)*2^(36-v.r a) := by
    rw [←past.sites (v.r a) top] at init
    have g := physicalGap (Event.tapes k b) (Event.path k y) (v.r a) (36-v.r a) a init
    rw [Nat.add_sub_of_le (show v.r a≤36 by omega)] at g
    change Geometry.gap d _ (((Event.path k (b a)).site 36).val-((Event.path k y).site 36).val : ℤ) at g
    rw [center,sub_self] at g
    exact gapZero g mot
  by_cases u : v.d a=0
  · exact Or.inl u
  right
  split at f
  · simpa using su (d:= -v.d a) (by unfold Geometry.same;omega) (by omega)
  exact su f.symm u
#print axioms recentExcluded

def pruned (xs : List (Cover.Mark (Fin n))) :=
  (surviving xs).filter fun l => ∀ a ∈ l,ready v a

theorem prunedSum (xs : List (Cover.Mark (Fin n))) {y : Ticket} (q : SamePast k j x y)
    (hi : j ≤ 35) :
    finalBatch (populationBatch v xs) k y =
      ∑ live ∈ pruned v xs, finalBatch (estate v xs y live) k y := by
  rw [sectorSum]
  symm
  apply sum_subset (filter_subset _ _)
  intro live hl ex
  apply sum_eq_zero
  intro b hb
  exfalso
  apply ex
  refine mem_filter.mpr ⟨hl,?_⟩
  intro a u
  have ne : a ∉ owners xs := mem_compl.mp ((mem_powerset.mp hl) u)
  have inc := Fintype.mem_piFinset.mp hb a
  simp only [estate,if_neg ne,atStart,mem_filter,takeTicket,decide_eq_true u,decide_eq_true_eq] at inc
  exact recentExcluded v (b:=b) q hi a inc.1 inc.2

variable {p : Fin 44}
open Reentry.Partial Reentry.Paired
theorem grantPruned (v : Population k n p.val x) (e : realization k x p.val h b xs)
    (height : h ≤ 11) (last : p.val+h ≤ 46) (short : xs.length ≤ 10)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (dates : xs.length ≤ 44-p.val)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) :
    avg (fun c => finalBatch (populationBatch v xs) k (rolledTarget p x c)) ≤
      ∑ live ∈ pruned v xs, costBody (p:=p) v xs z live := by
  have study (c : Bits (36-(p.val+1))) : finalBatch (populationBatch v xs) k (rolledTarget p x c) =
      ∑ live ∈ pruned v xs, finalBatch (estate v xs (rolledTarget p x c) live) k (rolledTarget p x c) :=
    prunedSum v xs (pastWide c (by omega)) hi
  simp_rw [study]
  rw [sumAvg8]
  exact sum_le_sum fun live _ => closeGrant (p:=p) v e height last short lo hi dates z stop live

theorem pairPruned (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) (pos : 0 < z.i)
    (real : Reentry.Uniform2754.HighSource.history v.H b) :
    (∑ s, finalBatch (populationBatch v xs) k (fixed36 x s))/2 ≤
      ∑ live ∈ pruned v xs, costBody (p:=35) v xs z live / 2 := by
  have eq (s : Bool) (live : Finset (Fin n)) :
      estate v xs (fixed36 x s) live = estate v xs x live := by
    funext j
    unfold estate atStart
    rw [(preserved36 k x s).sites 36 le_rfl]
  have study (s : Bool) := prunedSum v xs (preserved36 k x s) le_rfl
  simp_rw [study,eq]
  rw [sum_comm,sum_div]
  apply sum_le_sum
  intro live _
  refine (close36 v e height short z stop pos live real).trans_eq ?_
  unfold costBody
  dsimp only
  rw [show 36-((35:Fin 44).val+1)=0 by decide, show (35:Fin 44).val+1+z.i-36=z.i by
    change 36+z.i-36=z.i;omega, pow_zero,sub_self,zero_mul,add_zero,div_one]
  rw [show (2:ℚ)^z.i=2^(z.i-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos]]
  ring
#print axioms grantPruned
#print axioms pairPruned
open Reentry.Partial Reentry.Paired
variable {m : Fin 9}
def fullMeasureP (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  match xs.getLast? with
  | none => 0
  | some z => ∑ live ∈ pruned v xs, costBody (p:=p) v xs z live

theorem grantedP (v : Population k n p.val x) (e : xs ∈ batches (p:=p) v m)
    (lo : 32 ≤ p.val) (hi : p.val < 36) (ord : ordered p m) :
    avg (fun c => finalBatch (populationBatch v xs) k (rolledTarget p x c)) ≤
      fullMeasureP (p:=p) v xs := by
  obtain ⟨len,b,_,act⟩ := batchSpec v e
  have nonempty : xs ≠ [] := by intro q;rw [q,List.length_nil] at len;omega
  have hz := List.getLast?_eq_some_getLast nonempty
  rw [fullMeasureP,hz]
  have size : xs.length ≤ 10 ∧ xs.length ≤ 44-p.val := by unfold ordered at ord;rw [if_pos (show p.val≤35 by omega)] at ord;omega
  exact grantPruned v act (span_le _) (by unfold span;omega) size.1 lo (by omega)
    size.2 _ hz

def rateTotalP (k : Fin 3) (p : Fin 44) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn p.isLt x,
    ∑ L ∈ batches (p:=p) (representative k hn p.isLt x H) m,
      fullMeasureP (p:=p) (representative k hn p.isLt x H) L

theorem grantSumsP (hn : 0<n) (lo : 32 ≤ p.val) (hi : p.val < 36) (ord : ordered p m) :
    avg (fun c => ∑ b : Bucket n, runBill k p m (rolledTarget p x c) b) ≤
      rateTotalP k p m hn x := by
  refine (avgMono (fun c => sumRegions hn (p:=p) (x:=x) (y:=rolledTarget p x c)
    (pastWide c (by omega)) (by unfold Event.digits rolledTarget;rw [Wide.ranks]) m)).trans ?_
  unfold rateTotalP
  simp only [sumAvg8]
  exact sum_le_sum fun H _ => sum_le_sum fun L hl => grantedP _ hl lo hi ord
def fastMeasureP (v : Population k n 35 x) (xs : List (Cover.Mark (Fin n))) :=
  if 0 < generation (xs.map Cover.forget) then fullMeasureP (p:=35) v xs / 2 else fullMeasureP (p:=35) v xs

set_option maxHeartbeats 2200000 in
theorem halfMeasureP (v : Population k n 35 x) (e : xs ∈ batches (p:=35) v m)
    (ord : ordered 35 m) :
    (∑ s, finalBatch (populationBatch v xs) k (fixed36 x s))/2 ≤ fastMeasureP v xs := by
  obtain ⟨len,b,real,act⟩ := batchSpec (p:=35) (m:=m) (xs:=xs) v e
  have nonempty : xs ≠ [] := by intro q;rw [q,List.length_nil] at len;omega
  let z := xs.getLast nonempty
  have hz : xs.getLast?=some z := List.getLast?_eq_some_getLast nonempty
  have short : xs.length ≤ 8 := by
    change (40 ≤ 35 ∨ m.val+3 ≤ 8) at ord
    omega
  have same : generation (xs.map Cover.forget)=z.i := by
    simp only [generation,List.getLast?_map,hz,Option.map_some,Option.getD_some]
    rfl
  rw [fastMeasureP,same,fullMeasureP,hz]
  by_cases p : 0 < z.i
  · rw [if_pos p]
    change _ ≤ (∑ live ∈ pruned v xs, costBody (p:=35) v xs z live) / 2
    conv_rhs => rw [sum_div]
    exact pairPruned v act (span_le _) short z hz p real
  rw [if_neg p]
  have u (s : Bool) : finalBatch (populationBatch v xs) k (fixed36 x s) ≤
      ∑ live ∈ pruned v xs, costBody (p:=35) v xs z live := by
    rw [prunedSum v xs (preserved36 k x s) le_rfl]
    exact sum_le_sum fun l _ => single36 v act (span_le _) short z hz (by omega) s l
  rw [Fintype.sum_bool,div_le_iff₀ (by norm_num : (0:ℚ)<2),mul_two]
  exact add_le_add (u true) (u false)
#print axioms halfMeasureP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

def fastTotalP (k : Fin 3) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn (by decide : 35 < 44) x,
    ∑ L ∈ batches (p:=35) (representative k hn (by decide : 35<44) x H) m,
      fastMeasureP (representative k hn (by decide : 35<44) x H) L

theorem sumFastP (hn : 0<n) (ord : ordered 35 m) :
    (∑ s, ∑ b : Bucket n, runBill k 35 m (fixed36 x s) b) / 2 ≤ fastTotalP k m hn x := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun s _ =>
    sumRegions (k:=k) (p:=35) hn (preserved36 k x s) (fixedDigits x s) m)
    (by norm_num : (0:ℚ)≤2)) ?_
  rw [sum_comm,sum_div]
  apply sum_le_sum
  intro H _
  rw [sum_comm,sum_div]
  exact sum_le_sum fun L hl => halfMeasureP _ hl ord

def scheduleTotalP (k : Fin 3) (p : Fin 44) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  if p=35 then fastTotalP k m hn x else rateTotalP k p m hn x

theorem grantPieceP (k : Fin 3) (hn : 0<n) (lo : 32 ≤ p.val) (hi : p.val < 36)
    (ord : ordered p m) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ Load.unitCap k *
      avg (fun x => scheduleTotalP k p m hn x / Fintype.card (Bucket n)) := by
  refine (outerDraw k n hi ord).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  by_cases eq : p=35
  · subst p
    rw [resample36]
    refine avgMono fun x => ?_
    simp only [scheduleTotalP,if_true,avg,←sum_div]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (sumFastP hn ord) (Nat.cast_nonneg _)
  rw [resampleBits (p.val+1) (36-(p.val+1)) (by omega)]
  refine avgMono fun x => ?_
  rw [scheduleTotalP,if_neg eq]
  refine le_trans ?_ (div_le_div_of_nonneg_right (grantSumsP (x:=x) (k:=k) hn lo hi ord)
    (Nat.cast_nonneg _))
  simp only [rolledTarget,avg,←sum_div]
  exact (div_right_comm ..).le

def scheduleBillP (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered p m then scale k i *
    (Load.unitCap k * avg (fun x => scheduleTotalP k p m (Nat.succ_pos i.val) x /
      Fintype.card (Bucket (i.val+1)))) else 0

theorem directEarlyP (k : Fin 3) (i : Fin 28) (lo : 32 ≤ p.val) (hi : p.val < 36) :
    direct p k i ≤ scheduleBillP k p i := by
  unfold direct scheduleBillP
  apply sum_le_sum
  intro m _
  split
  next ord =>
    unfold Late.part
    exact mul_le_mul_of_nonneg_left (grantPieceP k (Nat.succ_pos i.val) lo hi ord) (by unfold scale Load.commonPrice Load.common;positivity)
  exact le_rfl
#print axioms directEarlyP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

theorem massFraction (H : Fin n → Ticket → Prop) :
    (∏ i, ((batchOf (H i)).card : ℚ)) / Fintype.card (Bucket n) =
      probability (Reentry.Uniform2754.HighSource.history H) := by
  have one (i : Fin n) :
      probability (H i) = ((batchOf (H i)).card:ℚ)/Fintype.card Ticket := by
    unfold probability avg Masks.ind batchOf
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [historyProb]
  simp_rw [one]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [show Fintype.card (Bucket n)=(Fintype.card Ticket)^n by
    unfold Bucket;rw [Fintype.card_fun,Fintype.card_fin],Nat.cast_pow]

def rebate (xs : List (Cover.Mark (Fin n))) (live : Finset (Fin n)) (a : Fin n) : ℚ :=
  if a ∈ owners xs then 1 else if a ∈ live then 1/2^(min 11 (36-begins v a))
  else if a ∈ v.C then 1-1/2^(36-(j+1)) else 1

theorem rebateNN (live : Finset (Fin n)) (a : Fin n) : 0 ≤ rebate v xs live a := by
  unfold rebate
  split_ifs <;> first | positivity | exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1)
    (one_le_pow₀ (by norm_num : (1:ℚ)≤2)) |>.trans (by norm_num))

theorem massRebate (live : Finset (Fin n)) (a : Fin n) :
    ticketMass v xs live a = (batchOf (marked v xs a)).card * rebate v xs live a := by
  by_cases h : a ∈ owners xs
  · simp only [ticketMass,rebate,if_pos h,mul_one]
  have unmarked : marked v xs a = v.H a := by
    funext t
    exact propext ⟨And.left,fun q => ⟨q,fun z hz eq => False.elim (h (eq ▸ owns hz))⟩⟩
  simp only [ticketMass,rebate,if_neg h,unmarked]
  split_ifs <;> simp

theorem ratePositive (v : Population k n p.val x) (live : Finset (Fin n)) (a : Fin n) :
    0 ≤ ticketRate (p:=p) v xs live a := by
  unfold ticketRate ownerRate
  split_ifs <;> first | positivity | exact rateNN v a


theorem roleNN (v : Population k n p.val x) (z : Cover.Mark (Fin n)) (live : Finset (Fin n))
    (s : Status) :
    0 ≤ withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live) s := by
  unfold withRole trailPrice
  apply sum_nonneg
  intro S _
  apply mul_nonneg _ (_root_.Uniform2754.ChainScalarProof.table8_nonnegative _ _)
  apply prod_nonneg
  intro i _
  cases i with
  | none => simp only [Option.elim,liveRate]; split <;> positivity
  | some i =>
    simp only [Option.elim]
    split
    · unfold oldFee;positivity
    exact ratePositive v live i

def switchFee (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n)))
    (z : Cover.Mark (Fin n)) (live : Finset (Fin n)) :=
  let F := withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live)
  (∏ j, rebate v xs live j)*2^(p.val+1+z.i-36) *
        (F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending) / 2^(36-(p.val+1))

theorem switchNN (v : Population k n p.val x) (z : Cover.Mark (Fin n)) (live : Finset (Fin n)) :
    0 ≤ switchFee (p:=p) v xs z live := by
  have a := roleNN (xs:=xs) v z live .centered
  have b := roleNN (xs:=xs) v z live .pending
  have c := prod_nonneg (s:=univ) (fun i _ => rebateNN (xs:=xs) v live i)
  have d : 0 ≤ (2:ℚ)^(36-(p.val+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold switchFee
  dsimp only
  positivity

theorem priceSector (v : Population k n p.val x) (z : Cover.Mark (Fin n)) (live : Finset (Fin n))
    (hh : h ≤ 11) (last : p.val+h ≤ 46)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x p.val h b xs) :
    costBody (p:=p) v xs z live / Fintype.card (Bucket n) ≤
    probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * switchFee (p:=p) v xs z live := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (markedBound v hh last hb e) (switchNN v z live))
  rw [←massFraction]
  unfold costBody switchFee
  dsimp only
  simp_rw [massRebate]
  rw [prod_mul_distrib]
  exact le_of_eq (by ring)

#print axioms priceSector
def quoteMass (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  match xs.getLast? with
  | none => 0
  | some z => Reentry.Uniform2754.HighSource.sizeFactor xs.length * (∏ a ∈ owners xs, v.unit a) *
      ∑ live ∈ pruned v xs, switchFee (p:=p) v xs z live

theorem quoteBound (v : Population k n p.val x) (e : xs ∈ batches (p:=p) v m) :
    fullMeasureP (p:=p) v xs / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * quoteMass (p:=p) v xs := by
  obtain ⟨len,b,hb,act⟩ := batchSpec (p:=p) v e
  have ne : xs ≠ [] := by intro q;rw [q,List.length_nil] at len;omega
  have hz := List.getLast?_eq_some_getLast ne
  rw [fullMeasureP,quoteMass,hz]
  dsimp only
  rw [sum_div,←mul_assoc,←mul_assoc,mul_sum]
  exact sum_le_sum fun live _ => priceSector v _ live (span_le _) (by unfold span;omega) hb act
#print axioms quoteBound

def netMass (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  if p=35 ∧ 0 < generation (xs.map Cover.forget) then quoteMass (p:=p) v xs / 2
  else quoteMass (p:=p) v xs

def priceRegion (v : Population k n p.val x) (m : Fin 9) :=
  probability (Reentry.Uniform2754.HighSource.history v.H) *
      (∑ L ∈ batches (p:=p) v m,netMass (p:=p) v L)

theorem prices (hn : 0<n) :
    scheduleTotalP k p m hn x / Fintype.card (Bucket n) ≤
      ∑ H ∈ regions k hn p.isLt x,priceRegion (p:=p) (representative k hn p.isLt x H) m := by
  by_cases eq : p=35
  · subst p
    rw [scheduleTotalP,if_pos rfl,fastTotalP,sum_div]
    apply sum_le_sum
    intro H _
    rw [sum_div,priceRegion,mul_sum]
    apply sum_le_sum
    intro L hL
    have z := quoteBound (p:=35) (representative k hn (by decide : 35<44) x H) hL
    simp only [netMass,fastMeasureP,true_and]
    split
    · rw [div_right_comm,←mul_div_assoc]
      exact div_le_div_of_nonneg_right z (by norm_num)
    exact z
  rw [scheduleTotalP,if_neg eq,rateTotalP,sum_div]
  apply sum_le_sum
  intro H _
  rw [sum_div,priceRegion,mul_sum]
  apply sum_le_sum
  intro L hL
  rw [netMass,if_neg (fun e => eq e.1)]
  exact quoteBound (p:=p) _ hL
#print axioms prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
