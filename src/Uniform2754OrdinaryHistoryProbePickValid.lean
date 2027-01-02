import Uniform2754OrdinaryHistoryProbePickStages
import Uniform2754OrdinaryHistoryDrawMenus
import Uniform2754OrderedFine
import Uniform2754OrdinaryHistoryProbeOwnerSplitSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
section
section
section
section
section
variable {H : Type} [Fintype H] [DecidableEq H]

variable (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (S : Finset H) (f : Gain H) (A : Finset Wide.Ticket)

theorem drawTerms :
    stages J C rule n h k (fun d => actual S f (prepend (role Unit A) d)) =
      ∑ i ∈ S,∑ t ∈ A,stages J C rule n h k
        (actual (S.erase i) (fun q => f (attach (onePlan i t) q))) := by
  have e (d : Chart) : actual S f (prepend (role Unit A) d) =
      ∑ i ∈ S,∑ t ∈ A,actual (S.erase i) (fun q => f (attach (onePlan i t) q)) d :=
    firstRole A d.menu S f
  simp_rw [e]
  rw [linearStages]
  apply sum_congr rfl
  intro i _
  rw [linearStages]

theorem splitTerms (m : ℕ) :
    stages J C rule n h k (fun d => actual S f (prepend (role (Fin m) A) d)) =
      ∑ v : Fin m ↪ H,if univ.image v ⊆ S then
        ∑ z ∈ Fintype.piFinset (fun _ : Fin m => A),
          stages J C rule n h k (actual (S \ univ.image v) (fun q => f (attach (writeAt v z) q)))
        else 0 := by
  have e (d : Chart) : actual S f (prepend (role (Fin m) A) d) =
      ∑ v ∈ available (Fin m) S,∑ z ∈ Fintype.piFinset (fun _ : Fin m => A),
        actual (S \ univ.image v) (fun q => f (attach (writeAt v z) q)) d :=
    joinRoles _ d.menu S f
  simp_rw [e]
  rw [linearStages,←sum_filter]
  apply sum_congr rfl
  intro i _
  rw [linearStages]

theorem splitEnd (m : ℕ) :
    actual S f (role (Fin m) A) =
      ∑ v : Fin m ↪ H,if univ.image v ⊆ S then
        ∑ z ∈ Fintype.piFinset (fun _ : Fin m => A), f (writeAt v z)
        else 0 := by
  rw [←sum_filter]
  rfl

theorem nothing : actual S f vacant = f (fun _ => none) := noRoles _ _ _
end

variable {H : Type} [Fintype H] [DecidableEq H]

theorem indexPolicy (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Gain H) :
    ordered J C rule n h S k f = stages J C rule n h k (actual S f) := by
  induction n generalizing h S k f with
  | zero => exact (nothing S f).symm
  | succ n ih =>
    rw [ordered,stages]
    by_cases p : k=0
    · rw [if_pos p,if_pos p,nothing]
    rw [if_neg p,if_neg p]
    cases rule h k with
    | stop => exact (nothing S f).symm
    | draw =>
      dsimp only
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←mul_sum,drawTerms]
      simp_rw [ih]
    | split c =>
      dsimp only
      by_cases b : k ≤ c*h
      · rw [if_pos b,if_pos b]
        apply sum_congr rfl
        intro m _
        apply congrArg (· / (m.factorial:ℚ))
        by_cases h0 : k ≤ m*h
        · simp only [if_pos h0,splitEnd]
        simp only [if_neg h0,splitTerms,ih]
      rw [if_neg b,if_neg b,nothing]

theorem compiled (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Gain H) :
    evaluate (run J C rule n h S k) f = stages J C rule n h k (actual S f) :=
  (policy _ _ _ _ _ _ _ _).trans (indexPolicy _ _ _ _ _ _ _ _)
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

def accepts (p q : Wide.History2754.Plan H) := subplan q (attach p q)

def account (p : Wide.History2754.Plan H) (f : Gain H) : Gain H :=
  fun q => if accepts p q then f (attach p q) else 0

omit [DecidableEq H] in
theorem jointEval (A B : Bundle H) (f : Gain H) :
    evaluate (join A B) f = evaluate A (fun p => evaluate B (account p f)) := by
  let P := A.choices ×ˢ B.choices
  change (∑ e ∈ ((P.filter agree).image unionOf).image (pool (P.filter agree)),e.2*f e.1) = _
  rw [Wide.History2754.aggregate,sum_filter]
  unfold P
  rw [sum_product]
  unfold evaluate
  simp only [payOf,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold account
  by_cases h : agree (u,v)
  · rw [if_pos h,if_pos (show accepts u.1 v.1 from h)]
    rfl
  rw [if_neg h,if_neg (show ¬accepts u.1 v.1 from h),mul_zero,mul_zero]

def respects (A : Chart) (T : Finset Wide.Ticket) := ∀ i,A.menu i ⊆ T

theorem separatePay {A B : Chart} {X Y : Finset Wide.Ticket} (a : respects A X)
    (b : respects B Y) (sep : Disjoint X Y) (v : A.D ↪ H) (u : B.D ↪ H)
    (x : A.D → Wide.Ticket) (y : B.D → Wide.Ticket)
    (hx : x ∈ Fintype.piFinset A.menu) (hy : y ∈ Fintype.piFinset B.menu) :
    accepts (writeAt v x) (writeAt u y) ↔ Disjoint (univ.image u) (univ.image v) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro i hu hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,e⟩ := mem_image.mp hv
    have t := h _ _ (own u y j)
    rw [attach,←e,own] at t
    have r : x k=y j := Option.some.inj t
    exact disjoint_left.mp sep (a _ (Fintype.mem_piFinset.mp hx k))
      (by rw [r];exact b _ (Fintype.mem_piFinset.mp hy j))
  intro d i t ht
  have hu : i ∈ univ.image u := by
    by_contra e
    rw [remote _ _ _ e] at ht
    contradiction
  rw [attach,remote v x i (disjoint_left.mp d hu)]
  exact ht
end

variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] in
theorem remainIff (S U V : Finset H) :
    U ⊆ S \ V ↔ U ⊆ S ∧ Disjoint U V := by
  constructor
  · intro h
    exact ⟨fun _ hi => (mem_sdiff.mp (h hi)).1,
      disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (h hi)).2)⟩
  exact fun ⟨a,b⟩ _ hi => mem_sdiff.mpr ⟨a hi,disjoint_left.mp b hi⟩

theorem remain {A B : Chart} {X Y : Finset Wide.Ticket} (a : respects A X)
    (b : respects B Y) (sep : Disjoint X Y) (v : A.D ↪ H)
    (x : A.D → Wide.Ticket) (hx : x ∈ Fintype.piFinset A.menu)
    (S : Finset H) (f : Gain H) :
    actual S (account (writeAt v x) f) B =
      actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) B := by
  have e : available B.D (S \ univ.image v) =
      (available B.D S).filter (fun u : B.D ↪ H => Disjoint (univ.image u) (univ.image v)) := by
    ext u
    rw [available,available,mem_filter,mem_filter,mem_filter,remainIff]
    exact (and_assoc).symm
  unfold actual roleSum
  rw [e,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : Disjoint (univ.image u) (univ.image v)
  · rw [if_pos h]
    apply sum_congr rfl
    intro y hy
    exact if_pos ((separatePay a b sep v u x y hx hy).mpr h)
  rw [if_neg h]
  apply sum_eq_zero
  intro y hy
  exact if_neg (fun t => h ((separatePay a b sep v u x y hx hy).mp t))
end

variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Scheme := (Chart → ℚ) → ℚ
structure PricesAt (A : Bundle H) (T : Finset Wide.Ticket) (S : Finset H)
    (K : Scheme) : Prop where
  bill : ∀ f,evaluate A f=K (actual S f)
  linear : ∀ {Y : Type} (s : Finset Y) (g : Y → Chart → ℚ),
    K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i)
  mono : ∀ g h : Chart → ℚ, (∀ d,respects d T → g d ≤ h d) → K g ≤ K h

theorem respectsPair {A B : Chart} {T : Finset Wide.Ticket}
    (x : respects A T) (y : respects B T) : respects (prepend A B) T := by
  rintro (i|j)
  · exact x i
  exact y j

theorem respectsEmpty (T : Finset Wide.Ticket) : respects vacant T := by
  intro i
  exact nomatch (show Empty from i)

theorem monoStages (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g f : Chart → ℚ) (le : ∀ d,respects d C → g d ≤ f d) :
    stages J C rule n h k g ≤ stages J C rule n h k f := by
  have sub (v : ℕ) (D : Type) [Fintype D] [DecidableEq D] :
      respects (role D (supportedAt J C v)) C := fun _ => filter_subset _ _
  induction n generalizing h k g f with
  | zero => exact le _ (respectsEmpty C)
  | succ n ih =>
    rw [stages,stages]
    by_cases b : k=0
    · rw [if_pos b,if_pos b];exact le _ (respectsEmpty C)
    rw [if_neg b,if_neg b]
    cases rule h k with
    | stop => exact le _ (respectsEmpty C)
    | draw =>
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ih
      · exact fun d hd => le _ (respectsPair (sub v Unit) hd)
    | split c =>
      dsimp only
      split
      · apply sum_le_sum
        intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        split
        · exact le _ (sub h (Fin m))
        apply ih
        · exact fun d hd => le _ (respectsPair (sub h (Fin m)) hd)
      exact le _ (respectsEmpty C)

theorem slotOk (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (S : Finset H) :
    PricesAt (run J C rule n h S k) C S (stages J C rule n h k) :=
  ⟨compiled J C rule n h S k,linearStages J C rule n h k,monoStages J C rule n h k⟩
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {A B : Bundle H} {X Y : Finset Wide.Ticket} {S : Finset H} {K P : Scheme}

theorem respectsExpand {a : Chart} (h : respects a X) (sub : X ⊆ Y) : respects a Y :=
  fun i => (h i).trans sub

theorem PricesAt.congr (h : PricesAt A X S K) {f g : Chart → ℚ}
    (e : ∀ a,respects a X → f a=g a) : K f=K g :=
  le_antisymm (h.mono _ _ (fun d h => (e d h).le)) (h.mono _ _ (fun d h => (e d h).ge))

def chain (K P : Scheme) : Scheme :=
  fun f => K (fun a => P (fun b => f (prepend a b)))

theorem PricesAt.combine (a : PricesAt A X S K) (b : PricesAt B Y S P)
    (sep : Disjoint X Y) : PricesAt (join A B) (X ∪ Y) S (chain K P) := by
  constructor
  · intro f
    rw [jointEval,a.bill,chain]
    apply a.congr
    intro d hd
    change roleSum d.menu S (fun p => evaluate B (account p f)) =
      P (fun e => actual S f (prepend d e))
    calc
      _ = ∑ v ∈ available d.D S,∑ x ∈ Fintype.piFinset d.menu,
        P (fun e => actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) e) := by
          apply sum_congr rfl
          intro v _
          apply sum_congr rfl
          intro x hx
          dsimp only
          rw [b.bill]
          exact b.congr (fun e he => remain hd he sep _ _ hx _ _)
      _ = _ := by
          have eq (e : Chart) : actual S f (prepend d e) =
              ∑ v ∈ available d.D S,∑ x ∈ Fintype.piFinset d.menu,
                actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) e :=
            joinRoles d.menu e.menu S f
          simp_rw [eq]
          rw [b.linear]
          apply sum_congr rfl
          intro v _
          rw [b.linear]
  · intro Z s g
    unfold chain
    simp_rw [b.linear]
    rw [a.linear]
  intro f g h
  apply a.mono
  intro x hx
  apply b.mono
  intro y hy
  exact h _ (respectsPair (respectsExpand hx subset_union_left) (respectsExpand hy subset_union_right))
end

variable {H : Type} [Fintype H] [DecidableEq H]

variable (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move) (n : ℕ)
  (S : Finset H)

def stackRun : List (Fin 4) → Bundle H
  | [] => unit
  | d::ds => join (run (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) S (due d)) (stackRun ds)

def stackQuotes : List (Fin 4) → Scheme
  | [] => fun f => f vacant
  | d::ds => chain (stages (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) (due d)) (stackQuotes ds)

def offered : List (Fin 4) → Finset Wide.Ticket
  | [] => ∅
  | d::ds => catalogue d (J d) ∪ offered ds

theorem atSlot {t : Wide.Ticket} {d : Fin 4} {j : ℕ} (h : t ∈ catalogue d j) : t.d=d := by
  obtain ⟨i,_,e⟩ := mem_biUnion.mp h
  split at e
  · obtain ⟨x,_,rfl⟩ := mem_image.mp e
    rfl
  simp at e

theorem atList {t : Wide.Ticket} {ds : List (Fin 4)} (h : t ∈ offered J ds) : t.d ∈ ds := by
  induction ds with
  | nil => simp [offered] at h
  | cons d ds ih =>
    rw [offered,mem_union] at h
    exact List.mem_cons.mpr (h.imp atSlot ih)

theorem stackOK (ds : List (Fin 4)) (nodup : ds.Nodup) :
    PricesAt (stackRun J due rule n S ds) (offered J ds) S (stackQuotes J due rule n ds) := by
  induction ds with
  | nil =>
    rw [stackRun,offered,stackQuotes]
    exact ⟨fun f => (evalUnit f).trans (nothing S f).symm,fun _ _ => rfl,
      fun _ _ h => h _ (respectsEmpty _)⟩
  | cons d ds ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nodup
    rw [stackRun,offered,stackQuotes]
    apply PricesAt.combine (slotOk _ _ _ _ _ _ _) (ih b)
    exact disjoint_left.mpr (fun t h e => a ((atSlot h) ▸ atList J e))
end

section
section
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)

def glue (a c : Finset (Wide.History2754.Plan H × ℚ)) :=
  let s := (a ×ˢ c).filter agree
  (s.image unionOf).image (pool s)

private theorem choices_join (A B : Draws.Bundle H) :
    (Draws.join A B).choices = glue A.choices B.choices := rfl

private theorem choices_merge {q z : ℕ} {b : H → Run} {x : Row H 8}
    (A B : Wide.History2754.Menu q z b x) :
    (Wide.History2754.mergeMenus A B).choices = glue A.choices B.choices := rfl

private theorem choices_merge7 {q z : ℕ} {r : H → Choice} {b : H → Run}
    {P : Wide.History2754.Plan H → Prop} (A B : Discount.Menu7 q z r b P) :
    (Discount.mergeMenus A B).choices = glue A.choices B.choices := rfl

def lateSlots (ds : List (Fin 4)) := ds.filter (fun d => decide (Wide.deficient b 8 x d))
def earlySlots (ds : List (Fin 4)) := ds.filter (fun d => decide (d ∈ Witness.suffix m k))

def later (ds : List (Fin 4)) := stackRun ceilingDepth
  (fun d => floorDue q z d (Fintype.card H)) rule n (univ.filter fun i => b i=.dark) (lateSlots b x ds)

def sooner (ds : List (Fin 4)) := stackRun (fun _ => 8)
  (fun d => laterDue q z d r) rule n (openOwners (Witness.block U r) b) (earlySlots m k ds)

theorem priceLate (ds : List (Fin 4)) :
    (retain8 q z b x rule n ds).choices=(later q z b x rule n ds).choices := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [retain8,later,lateSlots,List.filter_cons]
    by_cases h : Wide.deficient b 8 x d
    · rw [dif_pos h,if_pos (decide_eq_true h),stackRun]
      rw [choices_merge, choices_join, ih] <;> rfl
    rw [dif_neg h,if_neg (by simpa using h)]
    exact ih

theorem priceEarly (ds : List (Fin 4)) :
    (retain7 q z r b m U k rule n ds).choices=(sooner q z r b m U k rule n ds).choices := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [retain7,sooner,earlySlots,List.filter_cons]
    by_cases h : d ∈ Witness.suffix m k
    · rw [dif_pos h,if_pos (decide_eq_true h),stackRun]
      rw [choices_merge7, choices_join, ih] <;> rfl
    rw [dif_neg h,if_neg (by simpa using h)]
    exact ih
end

section
section
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)

def tailQuote (ds : List (Fin 4)) :=
  stackQuotes ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n (lateSlots b x ds)

def beginQuote (ds : List (Fin 4)) :=
  stackQuotes (fun _ => 8) (fun d => laterDue q z d r) rule n (earlySlots m k ds)

theorem earlyEval (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Gain H) :
    (∑ e ∈ (retain7 q z r b m U k rule n ds).choices,e.2*f e.1) =
      beginQuote q z r m k rule n ds (actual (openOwners (Witness.block U r) b) f) := by
  rw [priceEarly]
  exact (stackOK (fun _ => 8) (fun d => laterDue q z d r) rule n
    (openOwners (Witness.block U r) b) (earlySlots m k ds) (nodup.filter _)).bill f

theorem lateEval (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Gain H) :
    (∑ e ∈ (retain8 q z b x rule n ds).choices,e.2*f e.1) =
      tailQuote q z b x rule n ds (actual (univ.filter fun i => b i=.dark) f) := by
  rw [priceLate]
  exact (stackOK ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n
    (univ.filter fun i => b i=.dark) (lateSlots b x ds) (nodup.filter _)).bill f

def quoteFine : Scheme :=
  match Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, Wide.deficient b 8 x i → i = d) then
      stages (ceilingDepth d) (catalogue d (ceilingDepth d)) (rule d) n
        (Draws.ceiling (ceilingDepth d) (catalogue d (ceilingDepth d)))
        (floorDue q z d (fineLimit b))
    else tailQuote q z b x rule n [0,1,2,3]
  | none => tailQuote q z b x rule n [0,1,2,3]

theorem fineEval (f : Gain H) :
    (∑ e ∈ (fine8 q z b x rule n).choices,e.2*f e.1) =
      quoteFine q z b x rule n (actual (univ.filter fun i => b i=.dark) f) := by
  unfold fine8 quoteFine
  split
  · rename_i d h
    conv_rhs => rw [h]
    dsimp only
    split
    · exact compiled _ _ _ _ _ _ _ _
    exact lateEval _ _ _ _ _ _ _ (by decide) _
  rename_i h
  rw [h]
  exact lateEval _ _ _ _ _ _ _ (by decide) _
end

variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

variable {S T : Finset H}
def nextSide (S T : Finset H) : ((↥S) ⊕ ↥(T \ S)) ↪ H :=
  ⟨Sum.elim Subtype.val Subtype.val,by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((mem_sdiff.mp j.property).2 ((show i.val=j.val from h) ▸ i.property)).elim
    · exact ((mem_sdiff.mp i.property).2 ((show j.val=i.val from h.symm) ▸ j.property)).elim
    exact congrArg Sum.inr (Subtype.ext h)⟩

theorem sideRange (h : S ⊆ T) (i : H) : i ∈ T ↔ ∃ y,nextSide S T y=i := by
  constructor
  · intro a
    by_cases b : i ∈ S
    · exact ⟨.inl ⟨i,b⟩,rfl⟩
    exact ⟨.inr ⟨i,mem_sdiff.mpr ⟨a,b⟩⟩,rfl⟩
  rintro ⟨s,rfl⟩
  cases s with
  | inl i => exact h i.property
  | inr i => exact (mem_sdiff.mp i.property).1

omit [DecidableEq D] in
theorem changeLabels {Y : Type} [Fintype Y] [DecidableEq Y]
    (u : Y ↪ H) (h : ∀ i,i ∈ S ↔ ∃ y,u y=i) (f : (D ↪ H) → ℚ) :
    (∑ v ∈ available D S,f v) = ∑ x : D ↪ Y,f (x.trans u) := by
  symm
  refine sum_bij (fun x _ => x.trans u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    exact (h _).mpr ⟨x d,rfl⟩
  · intro x _ y _ eq
    exact Function.Embedding.ext fun i => u.injective
      (congrArg (fun v : D ↪ H => v i) eq)
  intro v hv
  have e (d) := (h _).mp ((mem_filter.mp hv).2 (mem_image_of_mem v (mem_univ d)))
  choose y hy using e
  exact ⟨⟨y,fun i j eq => v.injective ((hy i).symm.trans ((congrArg u eq).trans (hy j)))⟩,
    mem_univ _,Function.Embedding.ext hy⟩
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

open Paired Wide.History2754.Witness
variable {G : Type} [Fintype G]

def common (r : H → Choice) (b : H → Run) := openOwners r b
def eligibleLate (b : H → Run) := univ.filter fun j => b j=.dark
def extra (r : H → Choice) (b : H → Run) := eligibleLate b \ common r b

theorem commonSub (r : H → Choice) (b : H → Run) : common r b ⊆ eligibleLate b :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩

theorem blockFirst (r : H → Choice) (b : H → Run) (U : Finset H) :
    openOwners (Witness.block U r) b = common r b \ U := by
  ext i
  unfold common openOwners
  rw [mem_filter,mem_sdiff,mem_filter]
  by_cases h : i ∈ U <;> simp [Witness.block,h]

theorem initialCount (r : H → Choice) (b : H → Run) :
    live8 b = Fintype.card H - (common r b).card - (extra r b).card := by
  have e : live8 b = ((eligibleLate b)ᶜ).card := by
    unfold live8
    congr 1
    ext i
    simp [eligibleLate]
  have sub := commonSub r b
  have := card_le_card sub
  have := card_le_univ (eligibleLate b)
  rw [e,card_compl,extra,card_sdiff_of_subset sub]
  omega

abbrev Named (D E G : Type) (r : H → Choice) (b : H → Run) :=
  Full (D ⊕ E) G (↥(common r b)) (↥(extra r b))

def front (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
  separate (x.1.trans (Function.Embedding.subtype _))

def back (r : H → Choice) (b : H → Run) (x : Named D E G r b) :=
  x.2.trans (nextSide (common r b) (eligibleLate b))

omit [DecidableEq D] [DecidableEq E] in
theorem labeledOwners (r : H → Choice) (b : H → Run)
    (f : (D ↪ H) → (E ↪ H) → (G ↪ H) → ℚ) :
    (∑ v ∈ available D (common r b),
      ∑ u ∈ available E (openOwners (Witness.block (univ.image v) r) b),
      ∑ t ∈ available G (eligibleLate b),f v u t) =
      ∑ x : Named D E G r b,f (front r b x).1 (front r b x).2 (back r b x) := by
  let S := common r b
  let T := eligibleLate b
  let F := fun y : (Σ _ : D ↪ H,E ↪ H) => ∑ t ∈ available G T,f y.1 y.2 t
  calc
    _ = ∑ y ∈ (available (D ⊕ E) S).image separate,F y := by
      rw [slices,sum_sigma]
      simp only [blockFirst,F,S,T]
    _ = ∑ x ∈ available (D ⊕ E) S,F (separate x) := by rw [sum_image separateInj.injOn]
    _ = _ := by
      have inc (i : H) : i ∈ S ↔ ∃ y : ↥S,Function.Embedding.subtype _ y=i :=
        ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩
      rw [changeLabels _ inc,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      exact changeLabels _ (sideRange (commonSub r b)) _
end

variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable {D : Type} [Fintype D] 
abbrev Job (D H : Type) := (D ↪ H) → Wide.History2754.Plan H → Gain H

def packet (r : H → Choice) (b : H → Run) (A B : Chart) (f : Job D H)
    (y : Named D A.D B.D r b) :=
  ∑ z ∈ Fintype.piFinset A.menu,∑ t ∈ Fintype.piFinset B.menu,
    f (front r b y).1 (writeAt (front r b y).2 z) (writeAt (back r b y) t)

theorem jointRoles (r : H → Choice) (b : H → Run) (A B : Chart) (f : Job D H) :
    (∑ v ∈ available D (common r b), actual (openOwners (Witness.block (univ.image v) r) b)
      (fun p => actual (eligibleLate b) (f v p) B) A)
    = ∑ y : Named D A.D B.D r b,packet r b A B f y := by
  rw [← show _ = ∑ y : Named D A.D B.D r b,packet r b A B f y from
    labeledOwners r b (fun (v : D ↪ H) (u : A.D ↪ H) (t : B.D ↪ H) =>
      ∑ z ∈ Fintype.piFinset A.menu,∑ a ∈ Fintype.piFinset B.menu,
      f v (writeAt u z) (writeAt t a))]
  apply sum_congr rfl
  intro v _
  unfold actual roleSum
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
end

variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)


structure Supported (K : Scheme) (T : Finset Wide.Ticket) : Prop where
  linear : ∀ {Y : Type} (s : Finset Y) (g : Y → Chart → ℚ),
    K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i)
  mono : ∀ g h : Chart → ℚ, (∀ d,respects d T → g d ≤ h d) → K g ≤ K h

theorem PricesAt.toSupported {A : Bundle H} {T : Finset Wide.Ticket} {S : Finset H}
    {K : Scheme} (a : PricesAt A T S K) : Supported K T := ⟨a.linear,a.mono⟩

theorem beginOK (ds : List (Fin 4)) (nodup : ds.Nodup) :
    Supported (beginQuote q z r m k rule n ds) (offered (fun _ => 8) (earlySlots m k ds)) :=
  (stackOK (fun _ => 8) (fun d => laterDue q z d r) rule n
    (∅ : Finset H) (earlySlots m k ds) (nodup.filter _)).toSupported

def fineSlots : List (Fin 4) :=
  match Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, Wide.deficient b 8 x i → i = d) then [d]
    else lateSlots b x [0,1,2,3]
  | none => lateSlots b x [0,1,2,3]

theorem fineOK : Supported (quoteFine q z b x rule n) (offered ceilingDepth (fineSlots b x)) := by
  have a := (stackOK ceilingDepth (fun d => floorDue q z d (Fintype.card H)) rule n
    (∅ : Finset H) (lateSlots b x [0,1,2,3])
    ((show ([0,1,2,3] : List (Fin 4)).Nodup by decide).filter _)).toSupported
  unfold quoteFine fineSlots
  cases Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
  | none => exact a
  | some d =>
    dsimp only
    split
    · rw [offered,offered,union_empty]
      exact ⟨linearStages _ _ _ _ _ _,monoStages _ _ _ _ _ _⟩
    exact a
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
