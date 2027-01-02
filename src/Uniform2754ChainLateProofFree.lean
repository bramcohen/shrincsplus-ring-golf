import Uniform2754ChainLateProofTableBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def localOK (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) (d : Mask) :=
  (∀ i ∈ d, 4*b.val+i.val < j) ∧
  (∀ i : Fin 4, 4*b.val+i.val < j → i ∉ d →
    ∃ l, 4*b.val+i.val < r l ∧ ∃ bit,
      directObservation (Event.path k x) (Event.path k (y l)) (4*b.val+i.val) bit) ∧
  (∀ i ∈ d, ∀ l, 4*b.val+i.val < r l →
    (Event.path k (y l)).site (4*b.val+i.val+1) ≠ Sibling (Event.path k x) (4*b.val+i.val)) ∧
  (needMask u d).card * 2 ≤ (univ.filter (fun i => 4*b.val < r i)).card ∧
  Duties (Event.path k x) (4*b.val) (needMask u d) (fun l => Event.path k (y l))

theorem edgeLocal {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) : localOK k x y j r b u d := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,rfl⟩ := mem_filter.mp m
  refine ⟨?_,?_,?_,pairCount g b,?_⟩
  · intro i hi
    obtain ⟨ht,_⟩ := (mem_filter.mp hi).2
    exact ht
  · intro i hi neg
    let t : Fin j := ⟨4*b.val+i.val,hi⟩
    have ok := g.2.1 t
    cases e : a t with
    | inl p =>
      obtain ⟨l,bit⟩ := p
      rw [e,geometry] at ok
      have f := (anchorSpec a l).2.1 _ (Logged.single t bit e)
      exact ⟨l,f.trans (g.1 l).1,bit,ok⟩
    | inr p =>
      exact (neg (mem_filter.mpr ⟨mem_univ _,hi,p,e⟩)).elim
  · intro i hi l live
    obtain ⟨ht,p,e⟩ := (mem_filter.mp hi).2
    exact g.2.2 ⟨_,ht⟩ ⟨p,e⟩ l live
  · intro i hi
    obtain ⟨t,eq,_⟩ := previousPair a b i hi
    refine ⟨by omega,fun o => ?_⟩
    obtain ⟨l,_,site⟩ := livePair g b i hi o
    exact ⟨l,site⟩

def localEdges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  univ.filter (localOK k x y j r b u)

theorem localTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (nn : ∀ t u, 0 ≤ V t u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ localEdges k x y j r b u, oneSlotCost j q b d *
        V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u) :
    jointPrice k x y j r q ≤ V 0 false := by
  apply twoState k x y j r q V last
  intro b u
  refine le_trans ?_ (step b u)
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => mem_filter.mpr ⟨mem_univ _,edgeLocal hd⟩)
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nn _ _))
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def singleEnd (k : Fin 3) (x y : Ticket) (j r : ℕ) : Prop :=
  r ≤ j+1 ∧ (r < j+1 → ¬together k x y r) ∧
  (r = 0 ∨ together k x y (r-1) ∨
    (r ≤ j ∧ ∃ u, directObservation (Event.path k x) (Event.path k y) (r-1) u) ∨
    (2 ≤ r ∧ (Event.path k y).site (r-1) ≠ Sibling (Event.path k x) (r-2) ∧
      ∃ u, Pair ((Event.path k y).site (r-1)) (Alias29.step (Sibling (Event.path k x) (r-2)) u)))

theorem logGeometry {y : Bucket n} {a : Schedule n j}
    (g : ∀ t : Fin j, geometry k x y t.val (a t)) {i s} (e : Logged a i s) :
    (s ≤ j ∧ ∃ u, directObservation (Event.path k x) (Event.path k (y i)) (s-1) u) ∨
    (2 ≤ s ∧ (Event.path k (y i)).site (s-1) ≠ Sibling (Event.path k x) (s-2) ∧
      ∃ u, Pair ((Event.path k (y i)).site (s-1)) (Alias29.step (Sibling (Event.path k x) (s-2)) u)) := by
  cases e with
  | single t u h =>
    have m := g t
    rw [h,geometry] at m
    exact .inl ⟨t.isLt,u,m⟩
  | double t p z h eq =>
    have m := g t
    rw [h,geometry] at m
    subst i
    exact .inr ⟨by omega,(m z).1,z,(m z).2⟩

theorem singleOfPlan {y : Bucket n} {a : Schedule n j} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (i : Fin n) : singleEnd k x (y i) j (r i) := by
  obtain ⟨l,u,mid,off⟩ := g.1 i
  refine ⟨u,off,?_⟩
  rcases l.eq_or_lt with e | lt
  · rw [← e]
    rcases (anchorSpec a i).1 with z | log
    · exact .inl z
    · exact .inr (.inr (logGeometry g.2.1 log))
  · exact .inr (.inl (mid _ (by omega : anchor a i ≤ r i - 1) (by omega)))

def choicesAt (k : Fin 3) (x y : Ticket) (j : ℕ) :=
  (range (j+2)).filter (singleEnd k x y j)

theorem supportByLabel (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :
    endSet k x y j p ⊆ Fintype.piFinset (fun i => choicesAt k x (y i) j) := by
  intro r m
  obtain ⟨a,g⟩ := (mem_filter.mp m).2.1
  apply Fintype.mem_piFinset.mpr
  intro i
  have s := singleOfPlan g i
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s.1),s⟩
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def freeEnds (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :=
  (Fintype.piFinset (fun i => choicesAt k x (y i) j)).filter fun r =>
    ∃ s, peakSet k x y j r s ∧ runProfile j r s = p

theorem freeCover (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :
    endSet k x y j p ⊆ freeEnds k x y j p :=
  fun _ m => mem_filter.mpr ⟨supportByLabel k x y j p m,(mem_filter.mp m).2.2⟩

theorem freeRuns {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (m : r ∈ freeEnds k x y j p) : ∃ q, matchesRow k x y r j q := by
  have off (i : Fin n) : r i < j+1 → ¬together k x (y i) (r i) :=
    (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp m).1 i)).2.2.1
  choose v hv eq using fun (b : Fin 11) l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  exact ⟨fun b l => .plain (v b l),fun b i h l => eq b l i.val i.isLt h⟩

theorem nonnegTable (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (b : ℕ) (u : Bool) : 0 ≤ table A w b u := by
  unfold table
  generalize 11-b = t
  induction t generalizing u with
  | zero => exact zero_le_one
  | succ t ih =>
    rw [backwardTable]
    exact sum_nonneg fun d _ => mul_nonneg (nn _ _) (ih _)

def freeCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (localEdges k x y j r) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem freeNonneg {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ freeEnds k x y j p) : 0 ≤ freeCost k x y j p r := by
  rw [freeCost,dif_pos h]
  exact mul_nonneg (div_nonneg (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)
    (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)) (nonnegTable _ _ (slotNN _ _) _ _)

theorem freeStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ freeCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  let V := table (localEdges k x y j r) (oneSlotCost j q)
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have up := localTransfer k x y j r q V (fun _ => le_rfl)
    (nonnegTable _ _ (slotNN _ _)) (fun b u => (tableStep _ _ b u).ge)
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,freeCost,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact mul_le_mul_of_nonneg_left up pos

def localBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ r ∈ freeEnds k x y j p, freeCost k x y j p r))

theorem localCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ localBill k n j p := by
  refine le_trans (jointCensus k hn hj p).1 ?_
  unfold jointBill localBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply avgMono
  intro y
  exact le_trans (sum_le_sum fun _ h => freeStep h)
    (sum_le_sum_of_subset_of_nonneg (freeCover k x y j p) (fun _ h _ => freeNonneg h))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
