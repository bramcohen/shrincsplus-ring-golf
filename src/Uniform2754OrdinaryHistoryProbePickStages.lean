import Uniform2754OrdinaryHistoryProbePickCount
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
variable {H : Type} [Fintype H] [DecidableEq H]

def evaluate (A : Bundle H) (f : Wide.History2754.Plan H → ℚ) :=
  ∑ e ∈ A.choices,e.2*f e.1

def attach (p q : Wide.History2754.Plan H) : Wide.History2754.Plan H :=
  fun i => match p i with
  | some t => some t
  | none => q i

omit [Fintype H] [DecidableEq H] in
theorem evalUnit (f : Wide.History2754.Plan H → ℚ) : evaluate unit f=f (fun _ => none) := by
  simp [evaluate,unit]

omit [DecidableEq H] in
theorem evalJoin (A B : Bundle H) (S T : Finset H) (dis : Disjoint S T)
    (a : safe A S) (b : safe B T) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (join A B) f = evaluate A (fun p => evaluate B (fun q => f (attach p q))) := by
  let P := A.choices ×ˢ B.choices
  have ok : P.filter agree=P := by
    apply filter_true_of_mem
    intro v hv i t h
    obtain ⟨x,y⟩ := mem_product.mp hv
    unfold unionOf
    split
    · rename_i k eq
      exact False.elim (disjoint_left.mp dis (a _ x _ _ eq) (b _ y _ _ h))
    exact h
  change (∑ e ∈ ((P.filter agree).image unionOf).image (pool (P.filter agree)),e.2*f e.1) = _
  rw [ok,Wide.History2754.aggregate]
  unfold P
  rw [sum_product]
  unfold evaluate
  simp only [payOf,mul_sum,mul_assoc]
  rfl

theorem evalPick (S : Finset H) (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (pick S C) f = ∑ p ∈ assign S C,f p := by
  rw [evaluate,pick]
  dsimp only
  rw [sum_image]
  · simp
  intro x _ y _ h
  exact congrArg Prod.fst h
end

variable {H : Type} [Fintype H] [DecidableEq H]

variable {S : Finset H} {J k h c : ℕ}

theorem evalSplit (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n : ℕ) (S : Finset H) (f : Wide.History2754.Plan H → ℚ) (pos : k ≠ 0)
    (use : rule h k=.split c) (room : k ≤ c*h) :
    evaluate (run J C rule (n+1) h S k) f =
      ∑ m ∈ range (c+1), (∑ v : Fin m ↪ H,
        let U := univ.image v
        if U ⊆ S then ∑ p ∈ assign U (supportedAt J C h),
          if k ≤ U.card*h then f p else
          evaluate (run J C rule n (belowHeight J C h) (S \ U) (k-U.card*h))
            (fun q => f (attach p q))
        else 0) / m.factorial := by
  rw [run,if_neg pos,use]
  dsimp only
  rw [if_pos room,evaluate,stackEval]
  simp only [one_mul]
  rw [splitSets]
  apply sum_congr rfl
  intro m _
  apply congrArg (· / (m.factorial:ℚ))
  apply sum_congr rfl
  intro v _
  let U := univ.image v
  split
  · have dis : Disjoint U (S \ U) := disjoint_left.mpr (fun i h l => (mem_sdiff.mp l).2 h)
    let B := if k ≤ U.card*h then (unit : Bundle H)
      else run J C rule n (belowHeight J C h) (S \ U) (k-U.card*h)
    have ok : safe B (S \ U) := by
      unfold B;split
      · exact safeUnit
      exact safeRun _ _ _ _ _ _ _
    change evaluate (join (pick U (supportedAt J C h)) B) f = _
    rw [evalJoin _ B _ _ dis (safePick (Subset.refl _)) ok,evalPick]
    apply sum_congr rfl
    intro p hp
    unfold B
    split
    · rw [evalUnit,show attach p (fun _ => none)=p from by
        funext i;unfold attach;cases p i <;> rfl]
    rfl
  rfl
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {J k h : ℕ}
theorem evalDraw (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n : ℕ) (S : Finset H) (f : Wide.History2754.Plan H → ℚ) (pos : k ≠ 0)
    (use : rule h k=.draw) :
    evaluate (run J C rule (n+1) h S k) f =
      ∑ i ∈ S,∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        ∑ p ∈ assign {i} (supportedAt J C v),
          evaluate (run J C rule n h (S.erase i) (k-v)) (fun q => f (attach p q)) := by
  rw [run,if_neg pos,use]
  dsimp only
  rw [evaluate,stackEval]
  apply sum_congr rfl
  intro i _
  rw [one_mul,stackEval]
  apply sum_congr rfl
  intro v _
  apply congrArg (((min v k : ℕ):ℚ)/k * ·)
  change evaluate (join (pick {i} (supportedAt J C v))
    (run J C rule n h (S.erase i) (k-v))) f = _
  rw [evalJoin _ _ {i} (S.erase i) (by simp) (safePick (Subset.refl _)) (safeRun _ _ _ _ _ _ _),
    evalPick]
end

variable {H : Type} [Fintype H] [DecidableEq H]

variable {D : Type} [Fintype D]

def writeAt (v : D ↪ H) (z : D → Wide.Ticket) : Wide.History2754.Plan H :=
  Function.extend v (some ∘ z) (fun _ => none)

omit [Fintype H] [Fintype D] [DecidableEq H] in
theorem own (v : D ↪ H) (z : D → Wide.Ticket) (i : D) :
    writeAt v z (v i)=some (z i) := v.injective.extend_apply _ _ _

omit [Fintype H] in
theorem remote (v : D ↪ H) (z : D → Wide.Ticket) (x : H) (h : x ∉ univ.image v) :
    writeAt v z x=none := by
  unfold writeAt
  exact Function.extend_apply' _ _ _ (by simpa using h)

theorem assignSum [DecidableEq D] (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) (v : D ↪ H) :
    (∑ p ∈ assign (univ.image v) C,f p) =
      ∑ z ∈ Fintype.piFinset (fun _ : D => C),f (writeAt v z) := by
  symm
  refine sum_bij (fun z _ => writeAt v z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro x
    split
    · rename_i h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [own]
      exact mem_image_of_mem _ (Fintype.mem_piFinset.mp hz i)
    rename_i h
    rw [remote v z x h]
    exact mem_singleton_self _
  · intro z _ y _ he
    funext i
    have e := congrFun he (v i)
    rw [own,own] at e
    exact Option.some.inj e
  intro p hp
  have h (i : D) : ∃ t ∈ C,some t=p (v i) := by
    have a := Fintype.mem_piFinset.mp hp (v i)
    rw [if_pos (mem_image_of_mem _ (mem_univ _))] at a
    exact mem_image.mp a
  choose z hz eq using h
  refine ⟨z,Fintype.mem_piFinset.mpr hz,?_⟩
  funext x
  by_cases b : x ∈ univ.image v
  · obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact (own _ _ _).trans (eq i)
  rw [remote _ _ x b]
  have a := Fintype.mem_piFinset.mp hp x
  symm
  simpa only [if_neg b,mem_singleton] using a
end

section
section
section
variable {H : Type} [Fintype H] [DecidableEq H]

def onePlan (j : H) (t : Wide.Ticket) : Wide.History2754.Plan H :=
  fun i => if i=j then some t else none

theorem oneAt (j : H) (C : Finset Wide.Ticket) (f : Wide.History2754.Plan H → ℚ) :
    (∑ p ∈ assign {j} C,f p) = ∑ t ∈ C,f (onePlan j t) := by
  symm
  refine sum_bij (fun t _ => onePlan j t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases e : i=j
    · subst i
      simp [onePlan,ht]
    simp [onePlan,e]
  · intro x _ y _ e
    simpa [onePlan] using congrFun e j
  intro p hp
  have m := Fintype.mem_piFinset.mp hp j
  simp only [mem_singleton,if_true] at m
  obtain ⟨t,ht,eq⟩ := mem_image.mp m
  refine ⟨t,ht,?_⟩
  funext i
  by_cases e : i=j
  · subst i;simpa [onePlan] using eq
  have a := Fintype.mem_piFinset.mp hp i
  simp [e] at a
  simp [onePlan,e,a]
end

variable {H : Type} [Fintype H] [DecidableEq H]

def ordered (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → Finset H → ℕ → (Wide.History2754.Plan H → ℚ) → ℚ
  | 0,_,_,_,f => f (fun _ => none)
  | n+1,h,S,k,f =>
    if k=0 then f (fun _ => none) else
    match rule h k with
    | .stop => f (fun _ => none)
    | .draw =>
      ∑ i ∈ S,∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        ∑ t ∈ supportedAt J C v,
          ordered J C rule n h (S.erase i) (k-v) (fun q => f (attach (onePlan i t) q))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1), (∑ v : Fin m ↪ H,
          let U := univ.image v
          if U ⊆ S then ∑ z ∈ Fintype.piFinset (fun _ : Fin m => supportedAt J C h),
            if k ≤ m*h then f (writeAt v z) else
            ordered J C rule n (belowHeight J C h) (S \ U) (k-m*h)
              (fun q => f (attach (writeAt v z) q))
          else 0) / m.factorial
      else f (fun _ => none)

theorem policy (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Wide.History2754.Plan H → ℚ) :
    evaluate (run J C rule n h S k) f = ordered J C rule n h S k f := by
  induction n generalizing h S k f with
  | zero => rw [run,ordered,evalUnit]
  | succ n ih =>
    rw [ordered]
    by_cases pos : k=0
    · rw [run,if_pos pos,if_pos pos,evalUnit]
    rw [if_neg pos]
    cases use : rule h k with
    | stop => rw [run,if_neg pos,use];exact evalUnit _
    | draw =>
      rw [evalDraw C rule n S f pos use]
      dsimp only
      simp_rw [oneAt,ih]
    | split c =>
      by_cases room : k ≤ c*h
      · rw [evalSplit C rule n S f pos use room]
        dsimp only
        rw [if_pos room]
        apply sum_congr rfl
        intro m _
        apply congrArg (· / (m.factorial:ℚ))
        apply sum_congr rfl
        intro v _
        simp only [card_image_of_injective _ v.injective,card_univ,Fintype.card_fin]
        split
        · rw [assignSum]
          simp_rw [ih]

        rfl
      rw [run,if_neg pos,use]
      dsimp only
      rw [if_neg room,if_neg room,evalUnit]
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def available (D : Type) [Fintype D] (S : Finset H) :=
  (univ : Finset (D ↪ H)).filter (fun p : D ↪ H => univ.image p ⊆ S)

def separate (v : (D ⊕ E) ↪ H) : Σ _ : D ↪ H,E ↪ H :=
  ⟨⟨fun i => v (.inl i),fun _ _ e => Sum.inl.inj (v.injective e)⟩,
   ⟨fun i => v (.inr i),fun _ _ e => Sum.inr.inj (v.injective e)⟩⟩

omit [Fintype H] [DecidableEq H] [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem separateInj : Function.Injective (separate (D:=D) (E:=E) (H:=H)) := by
  intro x y h
  apply Function.Embedding.ext
  rintro (i|j)
  · exact congrArg (fun z => z.1 i) h
  exact congrArg (fun z => z.2 j) h

omit [DecidableEq D] [DecidableEq E] in
theorem slices (S : Finset H) :
    (available (D ⊕ E) S).image separate =
      (available D S).sigma fun v => available E (S \ univ.image v) := by
  ext z
  rw [mem_image,mem_sigma]
  constructor
  · rintro ⟨v,h,rfl⟩
    have s := (mem_filter.mp h).2
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact s (mem_image_of_mem v (mem_univ (Sum.inl i : D ⊕ E)))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨s (mem_image_of_mem v (mem_univ (Sum.inr j : D ⊕ E))),?_⟩
    intro a
    obtain ⟨i,_,e⟩ := mem_image.mp a
    exact Sum.inl_ne_inr (v.injective (show v (.inl i)=v (.inr j) from e))
  rintro ⟨hx,hy⟩
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have ne (i : D) (j : E) : z.1 i ≠ z.2 j :=
    fun e => (mem_sdiff.mp (b (mem_image_of_mem _ (mem_univ j)))).2
      (mem_image.mpr ⟨i,mem_univ _,e⟩)
  let v : (D ⊕ E) ↪ H := ⟨Sum.elim z.1 z.2,by
    rintro (i|i) (j|j) k
    · exact congrArg Sum.inl (z.1.injective k)
    · exact (ne i j k).elim
    · exact (ne j i k.symm).elim
    exact congrArg Sum.inr (z.2.injective k)⟩
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  cases i with
  | inl i => exact a (mem_image_of_mem _ (mem_univ i))
  | inr j => exact (mem_sdiff.mp (b (mem_image_of_mem _ (mem_univ j)))).1
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

theorem splitWords (A : D → Finset Wide.Ticket) (B : E → Finset Wide.Ticket)
    (f : (D ⊕ E → Wide.Ticket) → ℚ) :
    (∑ z ∈ Fintype.piFinset (Sum.elim A B),f z) =
      ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (Sum.elim x y) := by
  have eq : (∑ q ∈ Fintype.piFinset A ×ˢ Fintype.piFinset B,
      f (Sum.elim q.1 q.2)) =
      ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (Sum.elim x y) := sum_product _ _ _
  rw [←eq]
  symm
  refine sum_bij (fun q _ => Sum.elim q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q h
    obtain ⟨x,y⟩ := mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    rintro (i|j)
    · exact Fintype.mem_piFinset.mp x i
    exact Fintype.mem_piFinset.mp y j
  · intro x _ y _ e
    exact Prod.ext (funext fun i => congrFun e (.inl i)) (funext fun j => congrFun e (.inr j))
  intro z h
  refine ⟨(fun i => z (.inl i),fun j => z (.inr j)),mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp h (.inl i)),
      Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp h (.inr j))⟩,?_⟩
  funext i
  cases i <;> rfl

omit [Fintype H] [DecidableEq D] [DecidableEq E] in
theorem writeBoth (v : (D ⊕ E) ↪ H) (x : D → Wide.Ticket) (y : E → Wide.Ticket) :
    writeAt v (Sum.elim x y) =
      attach (writeAt (separate v).1 x) (writeAt (separate v).2 y) := by
  funext i
  by_cases h : i ∈ univ.image v
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    rw [own]
    unfold attach
    cases a with
    | inl a =>
      have e : writeAt (separate v).1 x (v (.inl a))=some (x a) := own _ _ a
      rw [e];rfl
    | inr a =>
      have e : writeAt (separate v).2 y (v (.inr a))=some (y a) := own _ _ a
      have ne : v (.inr a) ∉ univ.image (separate v).1 := by
        intro k
        obtain ⟨d,_,eq⟩ := mem_image.mp k
        exact Sum.inl_ne_inr (v.injective (show v (.inl d)=v (.inr a) from eq))
      rw [remote _ _ _ ne,e];rfl
  have non (α : Type) [Fintype α] (f : α ↪ H) (k : ∀ j,∃ d,f j=v d) : i ∉ univ.image f := by
    intro l
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    obtain ⟨d,e⟩ := k j
    exact h (mem_image.mpr ⟨d,mem_univ _,e.symm⟩)
  rw [remote _ _ _ h,attach,remote _ _ _ (non D (separate v).1 (fun j => ⟨.inl j,rfl⟩)),
    remote _ _ _ (non E (separate v).2 (fun j => ⟨.inr j,rfl⟩))]
end

variable {H : Type} [Fintype H] [DecidableEq H]

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

abbrev Gain (H : Type) := Wide.History2754.Plan H → ℚ

def roleSum (A : D → Finset Wide.Ticket) (S : Finset H) (f : Gain H) :=
  ∑ v ∈ available D S,∑ z ∈ Fintype.piFinset A,f (writeAt v z)

theorem joinRoles (A : D → Finset Wide.Ticket) (B : E → Finset Wide.Ticket)
    (S : Finset H) (f : Gain H) :
    roleSum (Sum.elim A B) S f =
      ∑ v ∈ available D S,∑ x ∈ Fintype.piFinset A,
        roleSum B (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) := by
  let F := fun t : (Σ _ : D ↪ H,E ↪ H) =>
    ∑ x ∈ Fintype.piFinset A,∑ y ∈ Fintype.piFinset B,f (attach (writeAt t.1 x) (writeAt t.2 y))
  calc
    _ = ∑ v ∈ available (D ⊕ E) S,F (separate v) := by
      unfold roleSum
      apply sum_congr rfl
      intro v _
      rw [splitWords]
      simp only [writeBoth,F]
    _ = ∑ t ∈ (available (D ⊕ E) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by
      rw [slices,sum_sigma]
      apply sum_congr rfl
      intro v _
      unfold F roleSum
      rw [sum_comm]

theorem noRoles (A : Empty → Finset Wide.Ticket) (S : Finset H) (f : Gain H) :
    roleSum A S f=f (fun _ => none) := by
  have av : available Empty S = univ := by
    apply eq_univ_of_forall
    intro z
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i h
    obtain ⟨k,_⟩ := mem_image.mp h
    exact nomatch k
  have narrow : Fintype.piFinset A = {Empty.elim} := by
    ext x
    rw [Fintype.mem_piFinset,mem_singleton]
    exact ⟨fun _ => funext fun i => (nomatch i),fun _ i => nomatch i⟩
  have bare (v : Empty ↪ H) : writeAt v Empty.elim=(fun _ => none) := by
    funext i
    exact remote _ _ _ (by intro h;obtain ⟨k,_⟩ := mem_image.mp h; exact nomatch k)
  rw [roleSum,av,narrow]
  simp only [sum_singleton,bare,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_empty,
    Nat.descFactorial_zero,one_smul]
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable {D : Type} [Fintype D] [DecidableEq D]
def pin (i : H) : Unit ↪ H := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

theorem rangePin (i : H) : univ.image (pin i)={i} := by
  ext j
  rw [mem_image,mem_singleton]
  exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨(),mem_univ _,h.symm⟩⟩

theorem pinSum (S : Finset H) (f : (Unit ↪ H) → ℚ) :
    (∑ v ∈ available Unit S,f v) = ∑ i ∈ S,f (pin i) := by
  symm
  refine sum_bij (fun i _ => pin i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [rangePin];exact singleton_subset_iff.mpr hi⟩
  · intro i _ j _ eq
    exact congrArg (fun v : Unit ↪ H => v ()) eq
  intro v hv
  exact ⟨v (),(mem_filter.mp hv).2 (mem_image_of_mem _ (mem_univ ())),
    Function.Embedding.ext (fun x => by cases x;rfl)⟩

theorem firstRole (A : Finset Wide.Ticket) (B : D → Finset Wide.Ticket)
    (S : Finset H) (f : Gain H) :
    roleSum (Sum.elim (fun _ : Unit => A) B) S f =
      ∑ i ∈ S,∑ t ∈ A, roleSum B (S.erase i) (fun q => f (attach (onePlan i t) q)) := by
  rw [joinRoles,pinSum]
  apply sum_congr rfl
  intro i _
  have h := assignSum A (fun p => roleSum B (S.erase i) (fun q => f (attach p q))) (pin i)
  rw [rangePin,oneAt] at h
  rw [rangePin,sdiff_singleton_eq_erase]
  exact h.symm
end

variable {H : Type} [Fintype H] [DecidableEq H]

structure Chart where
  D : Type
  count : Fintype D
  eq : DecidableEq D
  menu : D → Finset Wide.Ticket

attribute [instance] Chart.count Chart.eq

def vacant : Chart := ⟨Empty,inferInstance,inferInstance,Empty.elim⟩

def prepend (A B : Chart) : Chart :=
  ⟨A.D ⊕ B.D,inferInstance,inferInstance,Sum.elim A.menu B.menu⟩

def role (D : Type) [Fintype D] [DecidableEq D] (C : Finset Wide.Ticket) : Chart :=
  ⟨D,inferInstance,inferInstance,fun _ => C⟩

def actual (S : Finset H) (f : Gain H) (A : Chart) := roleSum A.menu S f

def stages (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (Chart → ℚ) → ℚ
  | 0,_,_,g => g vacant
  | n+1,h,k,g =>
    if k=0 then g vacant else
    match rule h k with
    | .stop => g vacant
    | .draw =>
      ∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        stages J C rule n h (k-v) (fun d => g (prepend (role Unit (supportedAt J C v)) d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (let A := role (Fin m) (supportedAt J C h)
           if k ≤ m*h then g A else
           stages J C rule n (belowHeight J C h) (k-m*h) (fun d => g (prepend A d)))
           / m.factorial
      else g vacant

theorem linearStages {Y : Type} (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (s : Finset Y) (g : Y → Chart → ℚ) :
    stages J C rule n h k (fun d => ∑ i ∈ s,g i d) =
      ∑ i ∈ s,stages J C rule n h k (g i) := by
  induction n generalizing h k g with
  | zero => simp only [stages]
  | succ n ih =>
    simp only [stages]
    by_cases e : k=0
    · simp only [if_pos e]
    simp only [if_neg e]
    cases rule h k with
    | stop => rfl
    | draw =>
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←mul_sum]
      exact congrArg (_ * ·) (ih _ _ (fun i d => g i (prepend (role Unit (supportedAt J C v)) d)))
    | split c =>
      by_cases room : k ≤ c*h
      · simp only [if_pos room]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [←sum_div]
        by_cases p : k ≤ m*h
        · simp only [if_pos p]
        simp only [if_neg p]
        exact congrArg (· / (m.factorial:ℚ))
          (ih _ _ (fun i d => g i (prepend (role (Fin m) (supportedAt J C h)) d)))
      simp only [if_neg room]
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
