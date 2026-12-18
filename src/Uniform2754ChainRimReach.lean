import Uniform2754ChainRimLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]
def Tags (a : Scored H) (t : a.D → ℕ) :=
  ∀ (v : a.D ↪ H) (s : H → ℕ),
    (∀ i,a.apply v s (v i) = t i) ∧
    (∀ j,j ∉ univ.image v → a.apply v s j = s j)

def Regular (a : Scored H) := ∃ t, Tags a t

theorem noTags : Regular (noneScored : Scored H) := by
  refine ⟨fun _ => 0,fun v s => ⟨?_,fun _ _ => rfl⟩⟩
  intro i
  exact nomatch i

theorem newTags {a : Scored H} (D : Type) [Fintype D] [DecidableEq D] (h : ℕ)
    (ok : Regular a) : Regular (pushScores D h a) := by
  obtain ⟨t,ht⟩ := ok
  refine ⟨Sum.elim (fun _ => h) t,?_⟩
  intro v s
  change (D ⊕ a.D ↪ H) at v
  change (∀ i : D ⊕ a.D,
    a.apply (Assignment.separate v).2 (History2754.record s (univ.image (Assignment.separate v).1) h)
      (v i) = Sum.elim (fun _ => h) t i) ∧ _
  have aux := ht (Assignment.separate v).2 (History2754.record s (univ.image (Assignment.separate v).1) h)
  constructor
  · rintro (d|i)
    · have miss : v (.inl d) ∉ univ.image (Assignment.separate v).2 := by
        intro p
        obtain ⟨i,_,eq⟩ := mem_image.mp p
        have bad : Sum.inr i = Sum.inl d := v.injective eq
        contradiction
      rw [aux.2 _ miss,History2754.record,if_pos (show v (.inl d) ∈ univ.image (Assignment.separate v).1 from mem_image.mpr ⟨d,mem_univ _,rfl⟩)]
      rfl
    exact aux.1 i
  intro j hj
  have miss : j ∉ univ.image (Assignment.separate v).2 := by
    intro p
    obtain ⟨i,_,e⟩ := mem_image.mp p
    exact hj (mem_image.mpr ⟨.inr i,mem_univ _,e⟩)
  have miss' : j ∉ univ.image (Assignment.separate v).1 := by
    intro p
    obtain ⟨i,_,e⟩ := mem_image.mp p
    exact hj (mem_image.mpr ⟨.inl i,mem_univ _,e⟩)
  exact (aux.2 _ miss).trans (if_neg miss')

theorem restricted (rule : ℕ → ℕ → Move) (n h k : ℕ) (g f : Scored H → ℚ)
    (le : ∀ a,Regular a → g a ≤ f a) :
    scoreQuote rule n h k g ≤ scoreQuote rule n h k f := by
  induction n generalizing h k g f with
  | zero => exact le _ noTags
  | succ n ih =>
    rw [scoreQuote,scoreQuote]
    by_cases b : k=0
    · rw [if_pos b,if_pos b];exact le _ noTags
    rw [if_neg b,if_neg b]
    cases rule h k with
    | stop => exact le _ noTags
    | draw =>
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ih _ _ _ _ (fun a h => le _ (newTags Unit v h))
    | split c =>
      dsimp only
      split
      · apply sum_le_sum
        intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        split
        · exact le _ (newTags (Fin m) h noTags)
        exact ih _ _ _ _ (fun a ok => le _ (newTags (Fin m) h ok))
      exact le _ noTags

variable {u n : ℕ} {d : Fin 4} {m : Mask} {g : H → Status} {r : H → Choice}
    {z : H → Run} {s : Selection} {f : Mask → ℚ}

theorem recover (A B : Board H)
    (paid : ∀ x t,Regular t → ∀ a b,EligibleCharts (b:=z) d m x a b →
      netPlain u d g r z x t a b ≤ A x t a b ∧ netShift u d g r z x t a b ≤ B x t a b)
    (price : ∀ x,atRow n d m r z s A B x ≤ max 0 (f (maskOf 8 (Choice.plain ∘ z) x))) :
    Tariffs u n d m g r z s f := by
  let P : Board H := fun x t => if Regular t then A x t else netPlain u d g r z x t
  let Q : Board H := fun x t => if Regular t then B x t else netShift u d g r z x t
  refine ⟨P,Q,?_,?_⟩
  · intro x t a b ha
    by_cases h : Regular t
    · simpa only [P,Q,if_pos h] using paid x t h a b ha
    simp only [P,Q,if_neg h,le_refl,and_self]
  intro x
  refine le_trans ?_ (price x)
  unfold atRow contest
  dsimp only
  apply add_le_add
  · apply restricted
    intro a h
    simp only [P,if_pos h,le_refl]
  apply restricted
  intro a h
  simp only [Q,if_pos h,le_refl]

#print axioms recover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

variable {r : H → Choice} {b : H → Run} (d : Fin 4)
    (A B : Chart) {a : Scored H} {tag : a.D → ℕ}

def plainCosts (tag : a.D → ℕ) : a.D ⊕ A.D → Bool → ℚ
  | .inl i => firstMenu d false (tag i)
  | .inr i => menu (A.menu i) earlyUnit

def shiftCosts (tag : a.D → ℕ) : (Unit ⊕ a.D) ⊕ A.D → Bool → ℚ
  | .inl (.inl _) => anchor d
  | .inl (.inr i) => firstMenu d true (tag i)
  | .inr i => menu (A.menu i) earlyUnit

theorem plainPrice (h : Tags a tag) (y : Named a.D A.D B.D r b) :
    earlyMenu (D:=a.D) d (fun _ => none) (fun v => a.apply v (fun _ => 0)) A B y =
      plainCosts (a:=a) d A tag := by
  funext i
  cases i with
  | inr i => rfl
  | inl i =>
    have eq := (h (Assignment.front r b y).1 (fun _ => 0)).1 i
    change a.apply (Assignment.front r b y).1 _ (y.1 (.inl i)).val = tag i at eq
    simp only [earlyMenu,initialMenu,reduceCtorEq,if_false,eq]
    rfl

theorem shiftPrice (h : Tags a tag) (y : Named (Unit ⊕ a.D) A.D B.D r b) :
    earlyMenu (D:=Unit ⊕ a.D) d (fun v => some ((Assignment.separate v).1 ()))
      (fun v => a.apply (Assignment.separate v).2 (fun _ => 0)) A B y =
      shiftCosts (a:=a) d A tag := by
  funext i
  rcases i with ((a0|j)|i)
  · cases a0
    rw [earlyMenu,initialMenu]
    split
    · rfl
    · rename_i e; exact (e rfl).elim
  · let v := (Assignment.front r b y).1
    have eq := (h (Assignment.separate v).2 (fun _ => 0)).1 j
    have miss : some ((Assignment.separate v).1 ()) ≠ some (y.1 (.inl (.inr j))).val := by
      intro bad
      have e : Sum.inl () = (Sum.inr j : Unit ⊕ a.D) := v.injective (Option.some.inj bad)
      contradiction
    change a.apply (Assignment.separate v).2 _ (y.1 (.inl (.inr j))).val = tag j at eq
    dsimp only [v] at miss eq
    simp only [earlyMenu,initialMenu,if_neg miss,eq]
    rfl
  rfl

#print axioms plainPrice
#print axioms shiftPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
