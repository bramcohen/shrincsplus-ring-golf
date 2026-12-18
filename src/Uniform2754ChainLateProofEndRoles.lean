import Uniform2754ChainLateProofFree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def ending (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) :=
  univ.filter fun l => r l = t+1 ∧ ¬together k x (y l) t

theorem needsLog {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ} {l : Fin n}
    {t : ℕ} (g : pathPlan k x y r a) (m : l ∈ ending k x y r t) :
    Logged a l (t+1) := by
  obtain ⟨e,ne⟩ := (mem_filter.mp m).2
  obtain ⟨le,_,c,_⟩ := g.1 l
  have eq : anchor a l = t+1 := by
    by_contra h
    exact ne (c t (by omega) (by omega))
  exact eq ▸ ((anchorSpec a l).1.resolve_left (by omega))

def directlyNamed (a : Schedule n j) (t : ℕ) : Finset (Fin n) :=
  if h : t < j then
    match a ⟨t,h⟩ with
    | .inl z => {z.1}
    | .inr _ => ∅
  else ∅

def pairNamed (a : Schedule n j) (t : ℕ) : Finset (Fin n) :=
  if h : 0 < t ∧ t-1 < j then
    match a ⟨t-1,h.2⟩ with
    | .inl _ => ∅
    | .inr p => univ.image p
  else ∅

theorem listed {a : Schedule n j} {l : Fin n} {s : ℕ} (e : Logged a l s) :
    l ∈ directlyNamed a (s-1) ∪ pairNamed a (s-1) := by
  cases e with
  | single t u obs =>
    apply mem_union_left
    simp [directlyNamed,t.isLt,obs]
  | double t p z obs own =>
    apply mem_union_right
    rw [show t.val+2-1=t.val+1 by omega]
    simp [pairNamed,t.isLt,obs]
    cases z <;> simp [own]

theorem endingSub {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (t : ℕ) :
    ending k x y r t ⊆ directlyNamed a t ∪ pairNamed a t := by
  intro l m
  exact listed (needsLog g m)

theorem prevNamed (a : Schedule n j) (b : Fin 11) (i : Fin 4) :
    (pairNamed a (4*b.val+i.val)).card ≤
      if i ∈ needMask (incomingPair a b) (doubles a b) then 2 else 0 := by
  have has (t : Fin j) (h : t.val+1=4*b.val+i.val) (p) (e : a t = .inr p) :
      i ∈ needMask (incomingPair a b) (doubles a b) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    split
    · rename_i z
      apply decide_eq_true
      exact ⟨by omega,t,by omega,p,e⟩
    · rename_i z
      have eq : 4*b.val+(i.val-1)=t.val := by omega
      refine mem_filter.mpr ⟨mem_univ _,?_,p,?_⟩
      · simp only;omega
      · exact (congrArg a (Fin.ext eq)).trans e
  unfold pairNamed
  split
  · rename_i h
    cases e : a ⟨4*b.val+i.val-1,h.2⟩ with
    | inl => simp
    | inr p =>
      rw [if_pos (has _ (by simp only;omega) p e)]
      exact card_image_le.trans (by simp)
  · simp
#print axioms endingSub
#print axioms prevNamed
theorem nowNamed (a : Schedule n j) (b : Fin 11) (i : Fin 4) :
    (directlyNamed a (4*b.val+i.val)).card ≤
      if 4*b.val+i.val < j ∧ i ∉ doubles a b then 1 else 0 := by
  unfold directlyNamed
  split
  · rename_i h
    cases e : a ⟨4*b.val+i.val,h⟩ with
    | inl q =>
      have ne : i ∉ doubles a b := by
        intro hi
        obtain ⟨_,p,v⟩ := (mem_filter.mp hi).2
        rw [e] at v
        contradiction
      simp [h,ne]
    | inr => simp
  · simp

def capacity (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) (i : Fin 4) :=
  (if 4*b.val+i.val < j ∧ i ∉ d then 1 else 0) +
    (if i ∈ needMask u d then 2 else 0)

theorem endingBound {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) (i : Fin 4) :
    (ending k x y r (4*b.val+i.val)).card ≤ capacity j b u d i := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,rfl⟩ := mem_filter.mp m
  exact (card_le_card (endingSub g _)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (nowNamed a b i) (prevNamed a b i)))

#print axioms endingBound
def tightEdges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  (localEdges k x y j r b u).filter (fun d =>
    ∀ i : Fin 4, (ending k x y r (4*b.val+i.val)).card ≤ capacity j b u d i)

theorem tightTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    jointPrice k x y j r q ≤
      table (tightEdges k x y j r) (oneSlotCost j q) 0 false := by
  let V := table (tightEdges k x y j r) (oneSlotCost j q)
  apply twoState k x y j r q V (fun _ => le_rfl)
  intro b u
  refine le_trans ?_ (tableStep _ _ b u).ge
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edgeLocal hd⟩,endingBound hd⟩)
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nonnegTable _ _ (slotNN _ _) _ _))

theorem tableMono {A B : Fin 11 → Bool → Finset Mask} (sub : ∀ b u, A b u ⊆ B b u)
    (w : Fin 11 → Mask → ℚ) (nn : ∀ b d, 0 ≤ w b d) (b : ℕ) (u : Bool) :
    table A w b u ≤ table B w b u := by
  unfold table
  generalize 11-b = t
  have pos (m) (v) : 0 ≤ backwardTable B w m v := by
    induction m generalizing v with
    | zero => exact zero_le_one
    | succ m ih =>
      rw [backwardTable]
      exact sum_nonneg fun d _ => mul_nonneg (nn _ _) (ih _)
  induction t generalizing u with
  | zero => exact le_rfl
  | succ t ih =>
    rw [backwardTable,backwardTable]
    exact le_trans (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih _) (nn _ d))
      (sum_le_sum_of_subset_of_nonneg (sub _ _) (fun d _ _ => mul_nonneg (nn _ d) (pos _ _)))

theorem locallyTighter (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    table (tightEdges k x y j r) (oneSlotCost j q) 0 false ≤
      table (localEdges k x y j r) (oneSlotCost j q) 0 false :=
  tableMono (fun b u => filter_subset _ _) _ (slotNN j q) _ _

#print axioms tightTransfer
#print axioms locallyTighter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
