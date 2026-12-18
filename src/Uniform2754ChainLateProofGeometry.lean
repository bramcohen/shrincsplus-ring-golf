import Uniform2754ChainLateProofExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

theorem swapSite (k : Fin 3) (a : Ticket) (v : Vector11) (t : ℕ) (ht : t ≤ 44) :
    (Event.path k (rerank k a v)).site t = (Event.path k a).site t := by
  rw [←drawSite k _ _ ht,rerankCore,drawSite k _ _ ht]

theorem swapDir (k : Fin 3) (a : Ticket) (v : Vector11) (t : ℕ) (ht : t < 44) :
    (Event.path k (rerank k a v)).dir t = (Event.path k a).dir t := by
  change Event.turn (rerank k a v) t = Event.turn a t
  rw [←sameDir k _ _ ht,rerankCore,sameDir k _ _ ht]

theorem swapFactor (k : Fin 3) (x y : Ticket) (u v : Vector11) (t : ℕ) (hj : j < 44)
    (ht : t ≤ j+1) :
    rawFactor k (rerank k x u) (rerank k y v) j t = rawFactor k x y j t := by
  have h : t ≤ 44 := by omega
  simp only [rawFactor,together,face,releaseFrame,swapSite _ _ _ t h,swapDir _ _ _ j hj]
  repeat' first | rfl | exact Subsingleton.elim _ _ | congr 1

def geometry (k : Fin 3) (x : Ticket) (y : Bucket n) (t : ℕ) : ChoiceAt n → Prop
  | .inl (i,u) => directObservation (Event.path k x) (Event.path k (y i)) t u
  | .inr p => (∀ z, (Event.path k (y (p z))).site (t+1) ≠ Sibling (Event.path k x) t ∧
      Pair ((Event.path k (y (p z))).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) z))

def pathPlan (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ)
    (a : Schedule n j) :=
  (∀ i, stopped k x a i (y i) (r i)) ∧
  (∀ t : Fin j, geometry k x y t.val (a t)) ∧
  ∀ t : Fin j, (∃ p, a t = .inr p) → ∀ i, t.val < r i →
    (Event.path k (y i)).site (t.val+1) ≠ Sibling (Event.path k x) t.val

theorem pathPlanOf {a : Schedule n j} {r : Fin n → ℕ} {y : Bucket n}
    {z : Ranks (Fin n)} (hj : j < 44)
    (h : admissibleStops k (rerank k x z.2) (rerankBucket k y z) a r) :
    pathPlan k x y r a := by
  obtain ⟨pos,mask,finish⟩ := h
  have eq (i : Fin n) (t : ℕ) (ht : t ≤ j+1) :
      together k (rerank k x z.2) (rerankBucket k y z i) t ↔ together k x (y i) t := by
    simp only [together,rerankBucket,swapSite _ _ _ t (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨l,u,c,d⟩ := finish i
    exact ⟨l,u,fun t g lt => (eq i t (lt.le.trans u)).mp (c t g lt),
      fun lt w => d lt ((eq i _ u).mpr w)⟩
  · intro t
    have m := pos t
    have ht : t.val < 44 := t.isLt.trans hj
    cases e : a t with
    | inl p =>
      obtain ⟨i,u⟩ := p
      rw [e,positiveAt] at m
      simpa only [geometry,directObservation,rerankBucket,Sibling,swapSite _ _ _ _ ht.le,
        swapSite _ _ _ _ (Nat.succ_le_of_lt ht),swapDir _ _ _ _ ht] using m.1
    | inr p =>
      rw [e,positiveAt] at m
      simpa only [geometry,rerankBucket,Sibling,swapSite _ _ _ _ ht.le,
        swapSite _ _ _ _ (Nat.succ_le_of_lt ht),swapDir _ _ _ _ ht] using m
  · intro t p i hi
    have ht := t.isLt.trans hj
    have q := (mask.2 t).mpr p i hi
    intro e
    apply q
    left
    simpa only [rerankBucket,Sibling,swapSite _ _ _ _ ht.le,
      swapSite _ _ _ _ (Nat.succ_le_of_lt ht),swapDir _ _ _ _ ht] using e
#print axioms pathPlanOf
#print axioms swapFactor
def possibleEnds (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile)
    (r : Fin n → ℕ) :=
  (∃ a : Schedule n j, pathPlan k x y r a) ∧
  ∃ s, peakSet k x y j r s ∧ runProfile j r s = p

def endSet (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :=
  (Fintype.piFinset (fun _ : Fin n => range (j+2))).filter (possibleEnds k x y j p)

def pairedMasks (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) :=
  (univ.filter (fun a : Schedule n j => pathPlan k x y r a)).image (fun a => doubles a b)

def costAt (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ endSet k x y j p then netCharge k x y j r (mem_filter.mp h).2.2.choose else 0

theorem chargedEnd {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    0 ≤ costAt k x y j p r ∧ affordable k x y j r (costAt k x y j p r) := by
  rw [costAt,dif_pos h]
  have m := (mem_filter.mp h).2.2
  have peak := m.choose_spec.1
  exact ⟨div_nonneg (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)
    (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le),
    m.choose,peak.1,peak.2.1,le_rfl⟩

theorem physicalTally (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (x : Ticket) (y : Bucket n) (mass : (Fin n → ℕ) → ℚ)
    (paid : ∀ r ∈ endSet k x y j p, ∀ q : Fin 11 → Fin n → Choice, (∀ b i, (q b i).run.valid) →
      (∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
        cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val) →
      rankCost j q (pairedMasks k x y j r) ≤ mass r) :
    avg (fun z : Ranks (Fin n) =>
      tally k hn hj p (rerank k x z.2) (rerankBucket k y z)) ≤
      ∑ r ∈ endSet k x y j p, costAt k x y j p r * mass r := by
  refine rankedTally k hn hj p x y _ (pairedMasks k x y j) _ mass
    (fun _ m => (chargedEnd m).1) ?cover ?off paid
  case off =>
    intro r m i
    obtain ⟨a,h⟩ := (mem_filter.mp m).2.1
    exact (h.1 i).2.2.2
  case cover =>
    intro z H m
    obtain ⟨e,hit⟩ := mem_filter.mp m
    obtain ⟨mem,label⟩ := mem_filter.mp e
    have recd := assignedPlan k hn hj _ mem hit
    have geom := pathPlanOf hj recd
    obtain ⟨b,_,g⟩ := builtFrom k hn hj _ mem
    have hy : history (representative k hn hj (rerank k x z.2) H).H (rerankBucket k y z) := by
      rw [(represents k hn hj _ mem).1]
      exact hit
    let r := ends k hn hj (rerank k x z.2) H
    have upper (i : Fin n) : r i ≤ j+1 := (geom.1 i).2.1
    have same (i : Fin n) := swapFactor k x (y i) z.2 (fun t => z.1 t i) _ hj (upper i)
    have peak := isPeak g hy
    change peakSet _ _ _ _ r _ at peak
    unfold peakSet rerankBucket at peak
    simp_rw [same] at peak
    have good : r ∈ endSet k x y j p := mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (upper i)),
       ⟨_,geom⟩,_,peak,(labelByPeriod g).symm.trans label⟩
    refine ⟨good,fun b _ => mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,geom⟩,rfl⟩,?_⟩
    change affordable _ _ _ _ r _
    unfold affordable netCharge rerankBucket
    simp_rw [same]
    exact (chargedEnd good).2

#print axioms physicalTally
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
