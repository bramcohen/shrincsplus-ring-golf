import Uniform2754OrdinaryHistoryProbeAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
variable (k : Fin 3) (j : ℕ) (r : Ticket)
def sparsePrice (s : Screen j) (n : ℕ) :=
  ∑ b,∑ T ∈ (s.U b).powerset,
    (-1:ℚ)^T.card *
      (avg (fun x => tableStep k r (batchAtoms k j r b T) 11 (startVertex k x)))^n

theorem priceEval (s : Screen j) (n : ℕ) (hj : j<44) :
    (screened k j r s).quote n (screened k j r s).empty = sparsePrice k j r s n := by
  rw [screenStart _ _ _ _ _ hj]
  apply sum_congr rfl
  intro b _
  rw [signedSweep]
  apply sum_congr rfl
  intro T hT
  have h : ∀ q ∈ T,selected j b q :=
    fun q hq => s.need b q (mem_powerset.mp hT hq)
  rw [signedRow,avoidProduct k r j b T hj h,dpPrice]

theorem priceExact (n : ℕ) (hj : j<44) :
    probeOrdinary k j r n = sparsePrice k j r (completeScreen j) n := by
  rw [←priceEval k j r _ n hj]
  have e := fullProjection k j r hj n (fun _ => False)
  rw [billFrom,startStage] at e
  simpa only [probeOrdinary,screened,completeScreen,if_pos hj] using e

theorem trueCharge (n : ℕ) (hj : j<44) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun r => sparsePrice k j r (completeScreen j) n) := by
  rw [expandOrdinary]
  simp_rw [priceExact k j _ n hj]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (j : ℕ) (b : Bool)
def rootTest (i : Fin 44) (u : Bool) :=
  if i.val < j then Probe.early i.val u else
    .later i.val (u::List.replicate (44-i.val) false)

theorem rootRequired (i : Fin 44) (u : Bool) : rootTest j i u ∈ probes j b := by
  apply (allProbes _ _ _).mpr
  left
  unfold rootTest
  split
  · exact show i.val < j by assumption
  exact ⟨by omega,i.isLt,by rw [List.length_cons,List.length_replicate];omega⟩

theorem probeCount : 92 ≤ (probes j b).card := by
  let q : (Fin 44 × Bool) ⊕ Fin 4 → Probe :=
    Sum.elim (fun x => rootTest j x.1 x.2) Probe.last
  have inj : Function.Injective q := by
    rintro (⟨i,u⟩|i) (⟨h,v⟩|h) e <;>
      simp only [q,Sum.elim_inl,Sum.elim_inr,rootTest] at e <;>
      (try split_ifs at e) <;> simp_all [Fin.ext_iff]
  have g : univ.image q ⊆ probes j b := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    cases x with
    | inl a => exact rootRequired j b a.1 a.2
    | inr i => exact (allProbes _ _ _).mpr (Or.inl trivial)
  have e := card_le_card g
  rw [card_image_of_injective _ inj,card_univ] at e
  simpa using e

theorem branchCount (hj : j<44) : 2^(45-j) ≤ (probes j b).card := by
  have h : branches j ⊆ probes j b := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact (allProbes _ _ _).mpr (Or.inl ⟨le_rfl,hj,List.length_ofFn⟩)
  have m := card_le_card h
  unfold branches at m
  rw [card_image_of_injective,card_univ,bitCount] at m
  · exact m
  intro x y e
  exact List.ofFn_injective (Probe.later.inj e).2

theorem interiorCount (hj : j ≤ 27) : 262144 ≤ (probes j b).card :=
  (show 262144 = 2^18 by decide).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 18 ≤ 45-j)).trans (branchCount j b (by omega)))
end

abbrev AtomTrace := Atom → Prop
def unionTrace (x y : AtomTrace) := fun q => x q ∨ y q
def reads (k : Fin 3) (j : ℕ) (r : Ticket) (x : AtomTrace) : Claims :=
  fun q => ∃ z ∈ compileProbe k j r q,x z

variable (k : Fin 3) (j : ℕ) (r : Ticket) (x : AtomTrace)

theorem joinedReports (a : Ticket) :
    combineProbe (reads k j r x) (probe k j r a) =
      reads k j r (unionTrace x (fires k j r a)) := by
  funext q
  simp only [combineProbe,reads,probeHit,unionTrace,and_or_left,exists_or]

def reached (ys : List Bool) (t : ℕ) (z : Site) :=
  ∃ a ∈ tests ys t z,x a

theorem hitTail (b : Bool) (ys : List Bool) (t : ℕ) (z : Site) :
    reached x (b::ys) t z ↔
    x (.pair t (step z b)) ∨ reached x ys (t+1) (step z b) := by
  rw [reached,tests,exists_mem_insert]
  rfl

def frontGate : ℕ → ℕ → Site → Prop
  | 0,_,_ => False
  | n+1,t,z => ∀ b,x (.pair t (step z b)) ∨ frontGate n (t+1) (step z b)

theorem frontierIff (n t : ℕ) (z : Site) :
    frontGate x n t z ↔ ∀ ys : List Bool,ys.length=n → reached x ys t z := by
  induction n generalizing t z with
  | zero =>
    constructor
    · intro h;exact False.elim h
    intro e
    simpa [reached,tests] using e [] rfl
  | succ n ih =>
    rw [frontGate]
    constructor
    · intro h ys e
      cases ys with
      | nil => simp at e
      | cons b ys =>
        rw [hitTail]
        exact (h b).imp_right fun f => (ih _ _).mp f ys (by simpa using e)
    intro h b
    by_cases e : x (.pair t (step z b))
    · exact Or.inl e
    right
    apply (ih _ _).mpr
    intro ys g
    exact ((hitTail x b ys t z).mp (h (b::ys) (by simp [g]))).resolve_left e

def earlyGate (i : ℕ) (b : Bool) :=
  x (.turn i) ∨ x (.pair (i+1) (step (Sibling (Event.path k r) i) b))
def lateGate (i : ℕ) :=
  x (.turn i) ∨ frontGate x (45-i) (i+1) (Sibling (Event.path k r) i)

theorem readEarly (i : ℕ) (hi : i ≤ j) (b : Bool) :
    reads k j r x (.early i b) ↔ earlyGate k r x i b := by
  simp [reads,compileProbe,earlyGate,hi]

theorem readLate (i : ℕ) (lo : j ≤ i) (hi : i<44) :
    (∀ ys : List Bool,ys.length=45-i → reads k j r x (.later i ys)) ↔ lateGate k r x i := by
  rw [lateGate,frontierIff]
  constructor
  · intro e
    by_cases d : x (.turn i)
    · exact Or.inl d
    right
    intro ys h
    simpa [reads,compileProbe,lo,hi,h,d,reached] using e ys h
  intro e ys h
  simpa [reads,compileProbe,lo,hi,h,reached] using e.imp_right (fun f => f ys h)

def allGates :=
  j<44 ∧ ¬(∀ b,earlyGate k r x j b) ∧
    (∀ i < j,∀ b,earlyGate k r x i b) ∧
    (∀ i,j ≤ i → i<44 → lateGate k r x i) ∧ ∀ h,x (.last h)

theorem readsIff : enough j (reads k j r x) ↔ allGates k j r x := by
  constructor
  · rintro ⟨lt,miss,pre,post,last⟩
    exact ⟨lt,fun e => miss (fun b => (readEarly k j r x j le_rfl b).mpr (e b)),
      fun i h b => (readEarly k j r x i h.le b).mp (pre i h b),
      fun i l h => (readLate k j r x i l h).mp (post i l h),
      fun h => by simpa [reads,compileProbe] using last h⟩
  rintro ⟨lt,miss,pre,post,last⟩
  exact ⟨lt,fun e => miss (fun b => (readEarly k j r x j le_rfl b).mp (e b)),
    fun i h b => (readEarly k j r x i h.le b).mpr (pre i h b),
    fun i l h => (readLate k j r x i l h).mpr (post i l h),
    fun h => by simpa [reads,compileProbe] using last h⟩
end

variable (k : Fin 3) (j : ℕ) (r : Ticket)

def tracePrice : ℕ → AtomTrace → ℚ
  | 0,x => Masks.ind (allGates k j r x)
  | n+1,x => avg fun a => tracePrice n (unionTrace x (fires k j r a))

theorem traceFrom (n : ℕ) (x : AtomTrace) :
    billFrom k j r (reads k j r x) n = tracePrice k j r n x := by
  induction n generalizing x with
  | zero => rw [billFrom,atZero,readsIff,tracePrice]
  | succ n ih =>
    rw [billStep,tracePrice]
    apply congrArg avg
    funext a
    rw [joinedReports,ih]

theorem traceEmpty (n : ℕ) :
    probeOrdinary k j r n = tracePrice k j r n (fun _ => False) := by
  have h := traceFrom k j r n (fun _ => False)
  have e : reads k j r (fun _ => False) = fun _ => False := by
    funext q
    simp [reads]
  rw [billFrom,e,startStage] at h
  exact h

theorem traceCharge (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun r => tracePrice k j r n (fun _ => False)) := by
  rw [expandOrdinary]
  simp_rw [traceEmpty]

def saturated (j : ℕ) (x : AtomTrace) : Atom → Prop
  | .turn i => x (.turn i)
  | .pair i y => x (.pair i y) ∨ j+1 < i ∧ i ≤ 45 ∧ frontGate x (45-i) (i+1) y
  | .last h => x (.last h)
  | .cover _ => False

theorem closurePreserves (x y : AtomTrace) (t n : ℕ) (z : Site) (h : t+n=46) :
    frontGate (unionTrace (saturated j x) y) n t z ↔
    frontGate (unionTrace x y) n t z := by
  induction n generalizing t z with
  | zero => simp [frontGate]
  | succ n ih =>
    rw [frontGate,frontGate]
    apply forall_congr'
    intro b
    rw [ih _ _ (by omega)]
    simp only [unionTrace,saturated]
    have m : frontGate x (45-t) (t+1) (step z b) →
        frontGate (unionTrace x y) n (t+1) (step z b) := by
      rw [show 45-t=n by omega,frontierIff,frontierIff]
      intro a u e
      obtain ⟨v,w,p⟩ := a u e
      exact ⟨v,w,Or.inl p⟩
    unfold unionTrace at m
    tauto


theorem closeGates (x y : AtomTrace) :
    allGates k j r (unionTrace (saturated j x) y) ↔ allGates k j r (unionTrace x y) := by
  have a (i) (hi : i ≤ j) (b) :
      earlyGate k r (unionTrace (saturated j x) y) i b ↔ earlyGate k r (unionTrace x y) i b := by
    simp [earlyGate,unionTrace,saturated,show ¬j+1 < i+1 by omega]
  have h (i) (hi : i<44) :
      lateGate k r (unionTrace (saturated j x) y) i ↔ lateGate k r (unionTrace x y) i := by
    unfold lateGate
    rw [closurePreserves j x y _ _ _ (by omega)]
    rfl
  constructor
  · rintro ⟨lt,miss,pre,post,last⟩
    exact ⟨lt,fun e => miss (fun b => (a j le_rfl b).mpr (e b)),
      fun i g b => (a i g.le b).mp (pre i g b),
      fun i l g => (h i g).mp (post i l g),last⟩
  rintro ⟨lt,miss,pre,post,last⟩
  exact ⟨lt,fun e => miss (fun b => (a j le_rfl b).mp (e b)),
    fun i g b => (a i g.le b).mpr (pre i g b),
    fun i l g => (h i g).mpr (post i l g),last⟩

theorem traceClosure (x y : AtomTrace) (n : ℕ) :
    tracePrice k j r n (unionTrace (saturated j x) y) =
    tracePrice k j r n (unionTrace x y) := by
  induction n generalizing y with
  | zero => rw [tracePrice,tracePrice,closeGates]
  | succ n ih =>
    rw [tracePrice,tracePrice]
    apply congrArg avg
    funext a
    have e (w : AtomTrace) :
        unionTrace (unionTrace w y) (fires k j r a) = unionTrace w (unionTrace y (fires k j r a)) := by
      funext q
      simp only [unionTrace,or_assoc]
    rw [e,e x,ih]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)

def rewarded (W : Probe → ℚ) (U : Finset Probe) (a : Ticket) :=
  if probe k j r a (.early j b) then 0 else
    ∏ q ∈ U,if probe k j r a q then W q else 1

def weightedSweep (G : Ticket → ℚ) : ℕ → Finset Probe → ℚ
  | 0,T => Masks.ind (T=∅)
  | n+1,T => avg fun a => G a * weightedSweep G n (T.filter fun q => ¬probe k j r a q)

theorem weightedEmpty (G : Ticket → ℚ) (n : ℕ) :
    weightedSweep k j r G n ∅ = (avg G)^n := by
  induction n with
  | zero => simp [weightedSweep,Masks.ind]
  | succ n ih =>
    rw [weightedSweep]
    simp only [filter_empty,ih]
    rw [pow_succ' (avg G) n,avg,←sum_mul,avg,div_mul_eq_mul_div]

variable (W : Probe → ℚ) (U : Finset Probe)
theorem compareMoment (hW : ∀ q ∈ U,1 ≤ W q) (n : ℕ) (T V : Finset Probe) (hV : V ⊆ U) :
    (∏ q ∈ V,W q)*probeSweep k j r b n (T∪V) ≤
    weightedSweep k j r (rewarded k j r b W U) n T := by
  induction n generalizing T V with
  | zero =>
    by_cases e : T∪V=∅
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp e
      simp [probeSweep,weightedSweep]
    rw [probeSweep,Masks.ind,if_neg e,mul_zero,weightedSweep,Masks.ind]
    split <;> norm_num
  | succ n ih =>
    rw [probeSweep,weightedSweep,←avgTimes]
    apply avgMono
    intro a
    unfold rewarded
    by_cases d : probe k j r a (.early j b)
    · simp [d]
    rw [if_neg d,if_neg d,filter_union]
    let P := fun q => probe k j r a q
    have e : (∏ q ∈ V,W q) =
        (∏ q ∈ V,if P q then W q else 1) * ∏ q ∈ V.filter (fun q => ¬P q),W q := by
      rw [←prod_filter,prod_filter_mul_prod_filter_not]
    have u : (∏ q ∈ V,if P q then W q else 1) ≤ (∏ q ∈ U,if P q then W q else 1) := by
      have e' (q) (h : q ∈ U) : 1 ≤ (if P q then W q else 1) := by
        split
        · exact hW _ h
        exact le_rfl
      rw [←prod_sdiff hV]
      exact le_mul_of_one_le_left
        (prod_nonneg (fun q h => zero_le_one.trans (e' q (hV h))))
        (one_le_prod (fun q h => e' q (mem_sdiff.mp h).1))
    rw [e,mul_assoc]
    have lo (q) (h : q ∈ U) : 0 ≤ W q := zero_le_one.trans (hW q h)
    exact mul_le_mul u (ih _ _ (Subset.trans (filter_subset _ _) hV))
      (mul_nonneg (prod_nonneg fun q h => lo q (hV (mem_filter.mp h).1)) (probeSweepNN ..))
      (prod_nonneg fun q h => by split;exact lo q h;exact zero_le_one)
end

structure Factors where
  block : (i : Fin 11) → Site → Bits 4 → Fin (radix i.val) → ℚ
  last : Site → PhysicalRanks.Column → ℚ

namespace Factors
variable (F : Factors) (k : Fin 3)
def factorsAt (c : Core k) (u : Vector11) (z : PhysicalRanks.Column) :=
  (∏ i,F.block i ((routeOf k c).site (4*i.val)) (letter k i c) (u i)) *
    F.last ((routeOf k c).site 44) z
def amount (a : Ticket) :=
  factorsAt F k (draw k a).1 (draw k a).2.1 (draw k a).2.2.1
def meanBlock (i : Fin 11) (x : Site) (v : Bits 4) := avg (F.block i x v)
def finalSite (x : Site) := avg (F.last x)
def band (c : Core k) (i : Fin 11) :=
  F.meanBlock i ((routeOf k c).site (4*i.val)) (letter k i c)
def factorCore :=
  avg fun c : Core k => (∏ b,F.band k c b)*F.finalSite ((routeOf k c).site 44)
theorem factorMean : avg (F.amount k) = F.factorCore k := by
  rw [avgCongr (draw k),avgProd]
  apply congrArg avg
  funext c
  rw [avgProd]
  simp only [amount,Equiv.apply_symm_apply,factorsAt]
  simp_rw [avgProd (A:=PhysicalRanks.Column) (B:=Event.Other k)]
  simp_rw [avgConst,avgTimes]
  rw [←show avg (fun u : Vector11 => ∏ i,F.block i ((routeOf k c).site (4*i.val))
      (letter k i c) (u i)) = ∏ b,F.band k c b by
    unfold band meanBlock avg
    rw [prod_div_distrib,Fintype.prod_sum (fun b z =>
      F.block b ((routeOf k c).site (4*b.val)) (letter k b c) z)]
    simp only [Vector11,Fintype.card_pi,Nat.cast_prod]]
  conv => rhs;rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext u
  exact mul_comm _ _
theorem older (i : Fin 11) (c : Core k) (v : Bits 4) {a : Fin 11} (ha : a.val < i.val) :
    F.band k (redraw k i c v) a = F.band k c a := by
  unfold band
  rw [redrawPos _ _ _ _ _ (by omega)]
  have e : letter k a (redraw k i c v) = letter k a c := by
    funext d
    rw [←letterDir,←letterDir,redrawPast _ _ _ _ _ (by omega)]
  rw [e]

def via (i : Fin 11) (G : Site → ℚ) (x : Site) :=
  avg fun v : Bits 4 => F.meanBlock i x v * G (through x v 4)

end Factors
end

namespace Factors
variable (F : Factors) (k : Fin 3)
def pastWords (n : ℕ) (c : Core k) :=
  ∏ b ∈ beforeWords n,F.band k c b

def partialCost (n : ℕ) (G : Site → ℚ) :=
  avg fun c : Core k => F.pastWords k n c * G ((routeOf k c).site (4*n))

theorem peel (i : Fin 11) (G : Site → ℚ) :
    F.partialCost k (i.val+1) G = F.partialCost k i.val (F.via i G) := by
  unfold partialCost
  rw [refresh k i]
  apply congrArg avg
  funext c
  rw [via,←avgTimes]
  apply congrArg avg
  funext v
  have e : beforeWords (i.val+1) = insert i (beforeWords i.val) := by
    ext a
    simp only [beforeWords,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have h : F.pastWords k i.val (redraw k i c v) = F.pastWords k i.val c :=
    prod_congr rfl (fun a ha => F.older k i c v (mem_filter.mp ha).2)
  have g : F.pastWords k (i.val+1) (redraw k i c v) =
      F.band k (redraw k i c v) i * F.pastWords k i.val c := by
    rw [←h,pastWords,pastWords,e,prod_insert (by simp [beforeWords])]
  rw [g,band,show 4*(i.val+1)=4*i.val+4 by omega,throughEq k i _ 4 le_rfl,
    recover,redrawPos _ _ _ _ _ le_rfl]
  ring

def tableStep : ℕ → Site → ℚ
  | 0 => F.finalSite
  | n+1 => F.via ⟨10-n,by omega⟩ (tableStep n)

theorem backwards (n : ℕ) (hn : n ≤ 11) :
    F.partialCost k (11-n) (F.tableStep n) = F.factorCore k := by
  induction n with
  | zero =>
    have h : beforeWords 11 = univ := by ext a;simp [beforeWords]
    simp only [partialCost,pastWords,Nat.sub_zero,h,tableStep,factorCore]
  | succ n ih =>
    rw [tableStep,show 11-(n+1)=10-n by omega,←peel F k ⟨10-n,by omega⟩]
    have e : (⟨10-n,by omega⟩:Fin 11).val+1=11-n := by dsimp;omega
    rw [e]
    exact ih (by omega)

theorem dpPrice : F.factorCore k =
    avg (fun x => F.tableStep 11 (startVertex k x)) := by
  rw [←backwards F k 11 le_rfl,partialCost,avgProd]
  apply congrArg avg
  funext x
  change avg (fun y : Bits 44 => F.pastWords k 0 (x,y) * F.tableStep 11 (startVertex k x)) = _
  simp [pastWords,beforeWords,avgConst]

end Factors
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure MomentRule (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) where
  U : Finset Probe
  W : Probe → ℚ
  F : Factors
  legal : ∀ q ∈ U,selected j b q
  unit : ∀ q ∈ U,1 ≤ W q
  localPay : ∀ a,rewarded k j r b W U a ≤ F.amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : MomentRule k j r b)

def MomentRule.price (n : ℕ) :=
  (avg (fun x => R.F.tableStep 11 (startVertex k x)))^n / ∏ q ∈ R.U,R.W q

theorem MomentRule.pay (n : ℕ) :
    probeSweep k j r b n R.U ≤ R.price n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  have pos : 0 < ∏ q ∈ R.U,R.W q := lt_of_lt_of_le zero_lt_one lower
  rw [MomentRule.price,le_div_iff₀ pos,mul_comm,←Factors.dpPrice,←Factors.factorMean]
  have h := compareMoment k j r b R.W R.U R.unit n ∅ R.U (Subset.refl _)
  rw [empty_union,weightedEmpty] at h
  apply h.trans
  refine pow_le_pow_left₀ ?_ (avgMono R.localPay) n
  unfold avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro a _
  unfold rewarded
  split
  · exact le_rfl
  apply prod_nonneg
  intro q hq
  split
  · exact zero_le_one.trans (R.unit q hq)
  exact zero_le_one

theorem momentUpper (S : ∀ b,MomentRule k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).price n := by
  let s : Screen j := ⟨fun b => (S b).U,fun b => (S b).legal⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).pay n))
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ)

def noHits (a : Ticket) (T : Finset Probe) := ∀ q ∈ T,¬probe k j r a q
def paidAverage (T : Finset Probe) := avg fun a => G a * Masks.ind (noHits k j r a T)
def paidTerm (n : ℕ) (T : Finset Probe) := (-1:ℚ)^T.card*(paidAverage k j r G T)^n

theorem paidStep (U : Finset Probe) (a : Ticket) (c : Finset Probe → ℚ) :
    G a * (∑ T ∈ (U.filter fun q => ¬probe k j r a q).powerset,c T) =
    ∑ T ∈ U.powerset,c T * (G a * Masks.ind (noHits k j r a T)) := by
  have s : (U.filter fun q => ¬probe k j r a q).powerset =
      U.powerset.filter (fun T => noHits k j r a T) := by
    ext T
    rw [mem_filter,mem_powerset,mem_powerset,noHits]
    constructor
    · intro h
      exact ⟨fun q hq => (mem_filter.mp (h hq)).1,fun q hq => (mem_filter.mp (h hq)).2⟩
    rintro ⟨t,h⟩ q hq
    exact mem_filter.mpr ⟨t hq,h q hq⟩
  rw [s,sum_filter,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [Masks.ind]
  split <;> ring

theorem weightedSigned (n : ℕ) (U : Finset Probe) :
    weightedSweep k j r G n U = ∑ T ∈ U.powerset,paidTerm k j r G n T := by
  induction n generalizing U with
  | zero =>
    have e : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
    simp only [prod_const] at e
    simp only [weightedSweep,paidTerm,pow_zero,mul_one,←e]
    by_cases h : U=∅
    · simp [Masks.ind,h]
    simp [Masks.ind,h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ n ih =>
    rw [weightedSweep]
    simp_rw [ih,paidStep k j r G U _ (paidTerm k j r G n)]
    unfold avg
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [←mul_sum,mul_div_assoc]
    change paidTerm k j r G n T * paidAverage k j r G T = _
    rw [paidTerm,paidTerm,pow_succ _ n,mul_assoc]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket)
theorem weightedMono {G F : Ticket → ℚ} (h : ∀ a,0 ≤ G a ∧ G a ≤ F a) (n : ℕ) (T : Finset Probe) :
    0 ≤ weightedSweep k j r G n T ∧ weightedSweep k j r G n T ≤ weightedSweep k j r F n T := by
  induction n generalizing T with
  | zero =>
    rw [weightedSweep,weightedSweep]
    exact ⟨by unfold Masks.ind;split <;> norm_num,le_rfl⟩
  | succ n ih =>
    rw [weightedSweep,weightedSweep]
    constructor
    · unfold avg
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun a _ => mul_nonneg (h a).1 (ih _).1
    apply avgMono
    intro a
    exact mul_le_mul (h a).2 (ih _).2 (ih _).1 ((h a).1.trans (h a).2)

structure Hybrid (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) extends MomentRule k j r b where
  T : Finset Probe
  specific : ∀ q ∈ T,selected j b q
  cost : Finset Probe → Factors
  exactFee : ∀ A ⊆ T,∀ a,F.amount k a * Masks.ind (noHits k j r a A) = (cost A).amount k a

variable {k : Fin 3} {j : ℕ} {r : Ticket} {b : Bool} (R : Hybrid k j r b)
def Hybrid.priceAll (n : ℕ) :=
  (∑ A ∈ R.T.powerset,(-1:ℚ)^A.card *
    (avg fun x => (R.cost A).tableStep 11 (startVertex k x))^n) / ∏ q ∈ R.U,R.W q

theorem Hybrid.row (n : ℕ) :
    probeSweep k j r b n (R.T ∪ R.U) ≤ R.priceAll n := by
  have lower : 1 ≤ ∏ q ∈ R.U,R.W q := one_le_prod R.unit
  rw [Hybrid.priceAll,le_div_iff₀ (lt_of_lt_of_le zero_lt_one lower),mul_comm]
  refine (compareMoment k j r b R.W R.U R.unit n R.T R.U (Subset.refl _)).trans ?_
  have h (a) : 0 ≤ rewarded k j r b R.W R.U a ∧ rewarded k j r b R.W R.U a ≤ R.F.amount k a := by
    refine ⟨?_,R.localPay _⟩
    unfold rewarded
    split
    · exact le_rfl
    exact prod_nonneg (fun q hq => by split;exact zero_le_one.trans (R.unit _ hq);exact zero_le_one)
  apply (weightedMono k j r h n R.T).2.trans_eq
  rw [weightedSigned]
  refine sum_congr rfl fun A hA => ?_
  rw [paidTerm,paidAverage,←Factors.dpPrice,←Factors.factorMean]
  simp_rw [R.exactFee A (mem_powerset.mp hA)]

theorem hybridUpper (S : ∀ b,Hybrid k j r b) (hj : j<44) (n : ℕ) :
    probeOrdinary k j r n ≤ ∑ b,(S b).priceAll n := by
  let s : Screen j := ⟨fun b => (S b).T ∪ (S b).U,
    fun b q h => (mem_union.mp h).elim ((S b).specific q) ((S b).legal q)⟩
  have h := Ledger.sound k j r (screened k j r s) n
  rw [screenStart k j r s n hj] at h
  exact h.trans (sum_le_sum (fun b _ => (S b).row n))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
