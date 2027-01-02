import Uniform2754OrdinaryHistoryProbePickStages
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
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
