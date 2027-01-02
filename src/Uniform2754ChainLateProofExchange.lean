import Uniform2754ChainLateProofMenuCell
import Uniform2754ChainRepairGapSignedCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def doubles (a : Schedule n j) (b : Fin 11) : Mask :=
  univ.filter fun i : Fin 4 => ∃ h : 4*b.val+i.val < j, ∃ p, a ⟨_,h⟩ = .inr p

def localHit (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) :=
  ∃ i, t < r i ∧ provides k x (y i) t

theorem maskHit {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (m : respects k x y r a) (b : Fin 11) (hb : 4*b.val ≤ j) (i : Fin 4)
    (hi : i.val ≤ j-4*b.val) :
    localHit k x y r (4*b.val+i.val) ↔ i.val < j-4*b.val ∧ i ∉ doubles a b := by
  have ne : localHit k x y r (4*b.val+i.val) ↔ ¬maskedOut k x y r (4*b.val+i.val) := by
    unfold localHit maskedOut
    simp
  rw [ne]
  by_cases h : 4*b.val+i.val < j
  · have eq := m.2 ⟨_,h⟩
    change (maskedOut k x y r (4*b.val+i.val) ↔ ∃ p, a ⟨_,h⟩ = .inr p) at eq
    rw [eq]
    simp only [doubles,mem_filter,mem_univ,true_and]
    exact ⟨fun miss => ⟨by omega,fun ⟨_,p,e⟩ => miss ⟨p,e⟩⟩,
      fun z ⟨p,e⟩ => z.2 ⟨h,p,e⟩⟩
  · rw [show 4*b.val+i.val = j by omega]
    simp [m.1,show ¬ i.val < j-4*b.val by omega]

theorem maskAverage (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (a : Schedule n j) (r : Fin n → ℕ) (q : Fin n → Choice)
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (matchHit : ∀ z, ∀ i : Fin 4, i.val ≤ j-4*b.val →
      (localHit k (X z) (Y z) r (4*b.val+i.val) ↔ hitAt b q z i)) :
    avg (fun z => Masks.ind (respects k (X z) (Y z) r a)) ≤
      Single.digitCost b (j-4*b.val) (doubles a b) q := by
  rw [← Single.averageTest]
  apply avgMono
  intro z
  have imp (m : respects k (X z) (Y z) r a) :
      ShortMask b (j-4*b.val) (doubles a b) q z :=
    fun i hi => (matchHit z i hi).symm.trans (maskHit m b hb i hi)
  unfold Masks.ind
  by_cases h : respects k (X z) (Y z) r a
  · rw [if_pos h, if_pos (imp h)]
  · rw [if_neg h]
    split <;> norm_num
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths
def cutEvent (k : Fin 3) (x y : Ticket) (r t : ℕ) : Reentry.Event :=
  if t < r then event (Event.path k y) (Event.path k x) t else .silent

theorem bidAt (k : Fin 3) (x y : Ticket) (r t u : ℕ) (h : Event.digits x t ≤ u) :
    (t < r ∧ provides k x y t) ↔
      Event.digits x t < (cutEvent k x y r t).bid u (Event.digits y t) := by
  by_cases lt : t < r
  · rw [cutEvent,if_pos lt,Reentry.event,Reentry.bidEq,provides,Sibling,(Event.path k y).follows]
    split_ifs <;> simp_all <;> omega
  · simp [cutEvent,lt,Reentry.Event.bid]

theorem rowHit (k : Fin 3) (b : Fin 11) (q : Fin n → Choice)
    (z : Row (Fin n) b) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (i : Fin 4)
    (hx : Event.digits x (4*b.val+i.val) = vec b.val z.2 i)
    (hy : ∀ l, Event.digits (y l) (4*b.val+i.val) = vec b.val (z.1 l) i)
    (slot : ∀ l, cutEvent k x (y l) (r l) (4*b.val+i.val) = (q l).run.atSlot i.val) :
    localHit k x y r (4*b.val+i.val) ↔ hitAt b q z i := by
  have h : Event.digits x (4*b.val+i.val) ≤ Paths.cap b.val := by
    rw [hx]
    exact Paths.bounded b.val z.2 (4*b.val+i.val)
  unfold localHit hitAt
  apply exists_congr
  intro l
  rw [bidAt k x (y l) (r l) _ _ h,slot,hx,hy]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

theorem truncatedRun (w : Run) (hw : w.valid) (c : ℕ) (_hc : c < 4)
    (off : (w.atSlot c).central = false) :
    ∃ v : Run, v.valid ∧ ∀ i, i < 4 →
      (if i < c then w.atSlot i else Reentry.Event.silent) = v.atSlot i := by
  cases w with
  | dark => exact ⟨.dark,trivial,fun i _ => by simp [Run.atSlot]⟩
  | initial d =>
    have lt : d < c := by
      simp only [Run.atSlot] at off
      split_ifs at off <;> simp [Reentry.Event.central] at off <;> omega
    refine ⟨.initial d,hw,fun i hi => ?_⟩
    split
    · rfl
    · simp [Run.atSlot,show ¬i<d by omega,show i≠d by omega]
  | joins a d =>
    by_cases early : c ≤ a
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i<a by omega]
      · rfl
    have lt : d < c := by
      simp only [Run.atSlot] at off
      split_ifs at off <;> simp [Reentry.Event.central] at off <;> omega
    refine ⟨.joins a d,hw,fun i hi => ?_⟩
    split
    · rfl
    · simp [Run.atSlot,show ¬i<a by omega,show i≠a by omega,
        show ¬i<d by omega,show i≠d by omega]
  | visit a =>
    by_cases h : a < c
    · refine ⟨.visit a,hw,fun i hi => ?_⟩
      split
      · rfl
      · simp [Run.atSlot,show i≠a by omega]
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i≠a by omega]
      · rfl
  | send a =>
    by_cases h : a < c
    · refine ⟨.send a,hw,fun i hi => ?_⟩
      split
      · rfl
      · simp [Run.atSlot,show i≠a by omega]
    · refine ⟨.dark,trivial,fun i hi => ?_⟩
      split
      · simp [Run.atSlot,show i≠a by omega]
      · rfl

theorem shapeAt (k : Fin 3) (x y : Ticket) (s r j : ℕ)
    (off : r < j+1 → ¬together k x y r) :
    ∃ v : Run, v.valid ∧ ∀ i, i < 4 → s+i ≤ j →
      cutEvent k x y r (s+i) = v.atSlot i := by
  by_cases before : r ≤ s
  · exact ⟨.dark,trivial,fun i _ _ => by simp [cutEvent,show ¬s+i<r by omega,Run.atSlot]⟩
  obtain ⟨w,hw,eq⟩ := Reentry.classify (Event.path k y) (Event.path k x) s
  by_cases h : r < s+4 ∧ r ≤ j
  · have d : (w.atSlot (r-s)).central = false := by
      rw [← eq _ (by omega),Bool.eq_false_iff]
      intro h'
      have e := (sameCenter _ _ _ _).mp h'
      rw [show s+(r-s)=r by omega] at e
      exact off (by omega) e
    obtain ⟨v,hv,g⟩ := truncatedRun w hw (r-s) (by omega) d
    refine ⟨v,hv,fun i hi _ => ?_⟩
    rw [← g i hi,← eq i hi,cutEvent,slot]
    split_ifs <;> first | rfl | omega
  · refine ⟨w,hw,fun i hi le => ?_⟩
    rw [cutEvent,if_pos (show s+i<r by omega)]
    exact eq i hi
theorem fixedRuns (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (b : Fin 11) (j : ℕ) (hb : 4*b.val ≤ j)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i)) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧
    ∀ i : Fin 4, i.val ≤ j-4*b.val → ∀ l,
      cutEvent k x (y l) (r l) (4*b.val+i.val) = (q l).run.atSlot i.val := by
  choose v hv eq using fun l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  exact ⟨fun l => .plain (v l),hv,fun i hi l => eq l i.val i.isLt (by omega)⟩

theorem rankBound (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (x : Ticket) (y : Bucket n) (a : Schedule n j) (r : Fin n → ℕ)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (px : ∀ z, Event.path k (X z) = Event.path k x)
    (py : ∀ z l, Event.path k (Y z l) = Event.path k (y l))
    (dx : ∀ z, ∀ i : Fin 4, Event.digits (X z) (4*b.val+i.val) = vec b.val z.2 i)
    (dy : ∀ z l, ∀ i : Fin 4, Event.digits (Y z l) (4*b.val+i.val) = vec b.val (z.1 l) i) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧
      avg (fun z => Masks.ind (respects k (X z) (Y z) r a)) ≤
        Single.digitCost b (j-4*b.val) (doubles a b) q := by
  obtain ⟨q,v,e⟩ := fixedRuns k x y r b j hb off
  refine ⟨q,v,maskAverage k b hb a r q X Y ?_⟩
  intro z i hi
  apply rowHit k b q z (X z) (Y z) r i (dx z i) (fun l => dy z l i)
  intro l
  rw [← e i hi l]
  simp only [cutEvent,px,py]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def anySchedule (k : Fin 3) (b : Fin 11) (x : Ticket) (y : Bucket n) (j : ℕ)
    (r : Fin n → ℕ) (M : Finset Mask) :=
  ∃ a : Schedule n j, respects k x y r a ∧ doubles a b ∈ M

theorem menuRank (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (px : ∀ z, Event.path k (X z) = Event.path k x)
    (py : ∀ z l, Event.path k (Y z l) = Event.path k (y l))
    (dx : ∀ z, ∀ i : Fin 4, Event.digits (X z) (4*b.val+i.val) = vec b.val z.2 i)
    (dy : ∀ z l, ∀ i : Fin 4, Event.digits (Y z l) (4*b.val+i.val) = vec b.val (z.1 l) i) :
    ∃ q : Fin n → Choice, (∀ i, (q i).run.valid) ∧ ∀ M : Finset Mask,
      avg (fun z => Masks.ind (anySchedule k b (X z) (Y z) j r M)) ≤
        ∑ m ∈ M, Single.digitCost b (j-4*b.val) m q := by
  obtain ⟨q,v,e⟩ := fixedRuns k x y r b j hb off
  refine ⟨q,v,fun M => ?_⟩
  let f := fun (z : Row (Fin n) b) (m : Mask) => Masks.ind (ShortMask b (j-4*b.val) m q z)
  have nn (z m) : 0 ≤ f z m := by unfold f Masks.ind; split <;> norm_num
  refine le_trans (b:=avg (fun z => ∑ m ∈ M, f z m)) (avgMono ?_) ?_
  · intro z
    by_cases h : anySchedule k b (X z) (Y z) j r M
    · rw [Masks.ind,if_pos h]
      obtain ⟨a,m,mem⟩ := h
      have test : ShortMask b (j-4*b.val) (doubles a b) q z := by
        intro i hi
        refine Iff.trans (rowHit k b q z (X z) (Y z) r i (dx z i) (fun l => dy z l i) ?_).symm
          (maskHit m b hb i hi)
        intro l
        rw [← e i hi l]
        simp only [cutEvent,px,py]
      have one : f z (doubles a b) = 1 := if_pos test
      exact one.ge.trans (single_le_sum (fun m _ => nn z m) mem)
    · rw [Masks.ind,if_neg h]
      exact sum_nonneg (fun m _ => nn z m)
  · simp_rw [← Single.averageTest]
    unfold avg
    rw [sum_comm,sum_div]
def rankEquiv (n : ℕ) : Ranks (Fin n) ≃ (∀ i : Fin 11, Row (Fin n) i) where
  toFun r i := (r.1 i,r.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowProduct (f : ∀ b : Fin 11, Row (Fin n) b → ℚ) :
    avg (fun z : Ranks (Fin n) => ∏ b, f b (z.1 b,z.2 b)) = ∏ b, avg (f b) := by
  rw [avgCongr (rankEquiv n)]
  change avg (fun z : ∀ b : Fin 11, Row (Fin n) b => ∏ b, f b (z b)) = _
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

def rowCost (b : Fin 11) (j : ℕ) (q : Fin n → Choice) (M : Finset Mask)
    (z : Row (Fin n) b) :=
  ∑ m ∈ M, Masks.ind (ShortMask b (j-4*b.val) m q z)

theorem rowCostAvg (b : Fin 11) (j : ℕ) (q : Fin n → Choice) (M : Finset Mask) :
    avg (rowCost b j q M) = ∑ m ∈ M, Single.digitCost b (j-4*b.val) m q := by
  simp_rw [← Single.averageTest]
  unfold avg rowCost
  rw [sum_comm,sum_div]

theorem allRows (j : ℕ) (q : Fin 11 → Fin n → Choice) (M : Fin 11 → Finset Mask)
    (P : Ranks (Fin n) → Prop)
    (witness : ∀ z, P z → ∀ b : Fin 11, 4*b.val ≤ j →
      ∃ m ∈ M b, ShortMask b (j-4*b.val) m (q b) (z.1 b,z.2 b)) :
    avg (fun z => Masks.ind (P z)) ≤
      ∏ b : Fin 11, if 4*b.val ≤ j then
        ∑ m ∈ M b, Single.digitCost b (j-4*b.val) m (q b) else 1 := by
  let f := fun (b : Fin 11) (z : Row (Fin n) b) =>
    if 4*b.val ≤ j then rowCost b j (q b) (M b) z else (1:ℚ)
  have nn (b z) : 0 ≤ f b z := by
    unfold f
    split
    · exact sum_nonneg fun m _ => by unfold Masks.ind;split <;> norm_num
    · exact zero_le_one
  refine le_trans (b:=avg (fun z : Ranks (Fin n) => ∏ b, f b (z.1 b,z.2 b))) (avgMono ?_) ?_
  · intro z
    by_cases h : P z
    · rw [Masks.ind,if_pos h]
      refine le_trans (b:=∏ _b : Fin 11, (1:ℚ)) (by simp)
        (prod_le_prod (fun _ _ => zero_le_one) ?_)
      intro b _
      unfold f
      split
      · rename_i le
        obtain ⟨m,hm,good⟩ := witness z h b le
        unfold rowCost
        refine le_trans ?_ (single_le_sum (fun m _ => ?_) hm)
        · rw [Masks.ind,if_pos good]
        · unfold Masks.ind;split <;> norm_num
      · exact le_rfl
    · rw [Masks.ind,if_neg h]
      exact prod_nonneg fun b _ => nn b _
  · rw [rowProduct]
    apply le_of_eq
    apply prod_congr rfl
    intro b _
    by_cases h : 4*b.val ≤ j
    · simp only [f,h,if_true]
      exact rowCostAvg b j (q b) (M b)
    · let : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
      simp only [f,h,if_false]
      rw [avgConst]

def rerank (k : Fin 3) (x : Ticket) (z : Vector11) :=
  (draw k).symm ((draw k x).1,z,(draw k x).2.2)

theorem rerankCore (k : Fin 3) (x : Ticket) (z : Vector11) :
    (draw k (rerank k x z)).1 = (draw k x).1 := by
  rw [rerank,Equiv.apply_symm_apply]

theorem rerankDigit (k : Fin 3) (x : Ticket) (z : Vector11) (b : Fin 11) (i : Fin 4) :
    Event.digits (rerank k x z) (4*b.val+i.val) = vec b.val (z b) i := by
  change Paths.ordinary (draw k (rerank k x z)).2.1 (4*b.val+i.val) = _
  rw [rerank,Equiv.apply_symm_apply,ordinaryAt _ _ b (by omega)]
  rfl

theorem rerankEvent (k : Fin 3) (x y : Ticket) (z u : Vector11)
    (r t : ℕ) (ht : t < 44) :
    cutEvent k (rerank k x z) (rerank k y u) r t = cutEvent k x y r t := by
  have e (a : Ticket) (v : Vector11) :
      (Event.path k (rerank k a v)).site t = (Event.path k a).site t := by
    rw [←drawSite k _ _ ht.le,rerankCore,drawSite k _ _ ht.le]
  have d (a : Ticket) (v : Vector11) :
      (Event.path k (rerank k a v)).dir t = (Event.path k a).dir t := by
    change Event.turn (rerank k a v) t = Event.turn a t
    rw [←sameDir k _ _ ht,rerankCore,sameDir k _ _ ht]
  simp only [cutEvent,Reentry.event,e,d]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def rerankBucket (k : Fin 3) (y : Bucket n) (z : Ranks (Fin n)) : Bucket n :=
  fun l => rerank k (y l) (fun b => z.1 b l)

def coveredRanks (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (M : Fin 11 → Finset Mask) (z : Ranks (Fin n)) :=
  ∃ a : Schedule n j, respects k (rerank k x z.2) (rerankBucket k y z) r a ∧
    ∀ b : Fin 11, 4*b.val ≤ j → doubles a b ∈ M b

def rankCost (j : ℕ) (q : Fin 11 → Fin n → Choice) (M : Fin 11 → Finset Mask) :=
  ∏ b : Fin 11, if 4*b.val ≤ j then
    ∑ m ∈ M b, Single.digitCost b (j-4*b.val) m (q b) else 1

theorem simultaneous (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (hj : j < 44)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i)) :
    ∃ q : Fin 11 → Fin n → Choice, (∀ b i, ((q b i).run).valid) ∧
    (∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
      cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val) ∧
    ∀ M, avg (fun z => Masks.ind (coveredRanks k x y j r M z)) ≤ rankCost j q M := by
  choose v hv eq using fun (b : Fin 11) l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  let q := fun b l => Choice.plain (v b l)
  refine ⟨q,hv,fun b i h l => eq b l i.val i.isLt h,fun M => ?_⟩
  apply allRows
  intro z hz b hb
  obtain ⟨a,valid,mem⟩ := hz
  refine ⟨doubles a b,mem b hb,?_⟩
  intro i hi
  have hit := maskHit valid b hb i hi
  refine Iff.trans (rowHit k b (q b) (z.1 b,z.2 b) (rerank k x z.2)
    (rerankBucket k y z) r i (rerankDigit k x z.2 b i)
    (fun l => rerankDigit k (y l) (fun d => z.1 d l) b i) ?_).symm hit
  intro l
  unfold rerankBucket
  rw [rerankEvent _ _ _ _ _ _ _ (by omega)]
  exact eq b l i.val i.isLt (by omega)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def oldRanks (k : Fin 3) (x : Ticket) (y : Bucket n) : Ranks (Fin n) :=
  (fun b i => (draw k (y i)).2.1 b,(draw k x).2.1)

abbrev Samples (n : ℕ) := Ticket × Bucket n × Ranks (Fin n)
def exchange (k : Fin 3) (v : Samples n) : Samples n :=
  (rerank k v.1 v.2.2.2,rerankBucket k v.2.1 v.2.2,oldRanks k v.1 v.2.1)

theorem exchangeTwice (k : Fin 3) (v : Samples n) : exchange k (exchange k v) = v := by
  rcases v with ⟨x,y,z,u⟩
  simp [exchange,oldRanks,rerankBucket,rerank]
  funext i
  simp [rerankBucket,rerank]

def swapRanks (k : Fin 3) (n : ℕ) : Samples n ≃ Samples n where
  toFun := exchange k
  invFun := exchange k
  left_inv := exchangeTwice k
  right_inv := exchangeTwice k

theorem averageRanks (k : Fin 3) (f : Ticket → Bucket n → ℚ) :
    avg (fun x => avg (f x)) =
    avg (fun x => avg (fun y => avg (fun z : Ranks (Fin n) =>
      f (rerank k x z.2) (rerankBucket k y z)))) := by
  let : Nonempty (Ranks (Fin n)) :=
    ⟨fun b _ => ⟨0,(Paths.limits b.val).1⟩, fun b => ⟨0,(Paths.limits b.val).1⟩⟩
  have h := avgCongr (swapRanks k n) (fun v => f v.1 v.2.1)
  change avg (fun v : Samples n => f v.1 v.2.1) =
    avg (fun v : Samples n => f (rerank k v.1 v.2.2.2) (rerankBucket k v.2.1 v.2.2)) at h
  simp only [Samples,avgProd (A:=Ticket),
    avgProd (A:=Bucket n),avgConst (A:=Ranks (Fin n))] at h
  exact h

theorem rankCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p = Load.unitCap k *
      avg (fun x => avg (fun y => avg (fun z : Ranks (Fin n) =>
        tally k hn hj p (rerank k x z.2) (rerankBucket k y z)))) := by
  rw [reprice,averageRanks k (tally k hn hj p)]

theorem rankedTally (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (x : Ticket) (y : Bucket n) (T : Finset (Fin n → ℕ))
    (M : (Fin n → ℕ) → Fin 11 → Finset Mask) (price mass : (Fin n → ℕ) → ℚ)
    (nn : ∀ r ∈ T, 0 ≤ price r)
    (cover : ∀ z : Ranks (Fin n), ∀ H ∈ overlaps k hn hj
      (rerank k x z.2) p (rerankBucket k y z),
      let r := ends k hn hj (rerank k x z.2) H
      r ∈ T ∧ (∀ b : Fin 11, 4*b.val ≤ j →
        doubles (planFor k hn hj (rerank k x z.2) H) b ∈ M r b) ∧
      affordable k (rerank k x z.2) (rerankBucket k y z) j r (price r))
    (off : ∀ r ∈ T, ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (paid : ∀ r ∈ T, ∀ q : Fin 11 → Fin n → Choice, (∀ b i, (q b i).run.valid) →
      (∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
        cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val) →
      rankCost j q (M r) ≤ mass r) :
    avg (fun z : Ranks (Fin n) =>
      tally k hn hj p (rerank k x z.2) (rerankBucket k y z)) ≤
      ∑ r ∈ T, price r * mass r := by
  let f := fun (r : Fin n → ℕ) (z : Ranks (Fin n)) =>
    price r * Masks.ind (coveredRanks k x y j r (M r) z)
  refine le_trans (b:=avg (fun z => ∑ r ∈ T, f r z)) (avgMono ?_) ?_
  · intro z
    refine stopsUpper k hn hj _ p _ T (fun r => f r z) ?_
      (fun H m => (cover z H m).1) ?_
    · intro r h
      exact mul_nonneg (nn r h) (by unfold Masks.ind;split <;> norm_num)
    · intro H m
      obtain ⟨e,hit⟩ := mem_filter.mp m
      have mem := (mem_filter.mp e).1
      obtain ⟨_,mask,bound⟩ := cover z H m
      have ok : coveredRanks k x y j (ends k hn hj (rerank k x z.2) H)
          (M (ends k hn hj (rerank k x z.2) H)) z :=
        ⟨_,(assignedPlan k hn hj _ mem hit).2.1,mask⟩
      unfold f
      rw [Masks.ind,if_pos ok,mul_one]
      exact discount k hn hj _ mem hit _ bound
  · have swap : avg (fun z => ∑ r ∈ T, f r z) = ∑ r ∈ T, avg (f r) := by
      unfold avg
      rw [sum_comm,sum_div]
    rw [swap]
    apply sum_le_sum
    intro r hr
    obtain ⟨q,v,e,up⟩ := simultaneous k x y r hj (off r hr)
    unfold f
    rw [avgTimes]
    exact mul_le_mul_of_nonneg_left ((up (M r)).trans (paid r hr q v e)) (nn r hr)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
