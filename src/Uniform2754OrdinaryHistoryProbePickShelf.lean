import Uniform2754OrdinaryHistoryProbePickBound
import Uniform2754OrdinarySelected
import Uniform2754OrdinaryNumeric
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
variable {H : Type} [Fintype H] [DecidableEq H]

structure Scored (H : Type) where
  D : Type
  count : Fintype D
  eq : DecidableEq D
  apply : (D ↪ H) → (H → ℕ) → H → ℕ

attribute [instance] Scored.count Scored.eq

abbrev Tip (H : Type) := Finset H → (H → ℕ) → ℚ

def noneScored : Scored H := ⟨Empty,inferInstance,inferInstance,fun _ s => s⟩

def pushScores (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) (a : Scored H) : Scored H :=
  ⟨D ⊕ a.D,inferInstance,inferInstance,fun v s =>
    a.apply (separate v).2 (record s (univ.image (separate v).1) h)⟩

def groupedTip (B : Tip H) (S V : Finset H) (s : H → ℕ) (a : Scored H) :=
  ∑ v ∈ available a.D S,B (V ∪ univ.image v) (a.apply v s)

theorem stopTip (B : Tip H) (S V : Finset H) (s : H → ℕ) :
    groupedTip B S V s noneScored = B V s := by
  have e (v : Empty ↪ H) : univ.image v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨j,_⟩ := mem_image.mp hi
    exact nomatch j
  have av : available Empty S=univ := eq_univ_of_forall (fun v =>
    mem_filter.mpr ⟨mem_univ _,by rw [e]; exact empty_subset _⟩)
  change (∑ v ∈ available Empty S,B (V ∪ univ.image v) s) = _
  simp only [av,e,union_empty,sum_const,card_univ,
    Fintype.card_embedding_eq,Fintype.card_empty,Nat.descFactorial_zero,one_smul]

theorem imageParts {D E : Type} [Fintype D] [Fintype E] (v : D ⊕ E ↪ H) :
    univ.image v = univ.image (separate v).1 ∪ univ.image (separate v).2 := by
  ext i
  rw [mem_union,mem_image,mem_image,mem_image]
  constructor
  · rintro ⟨(d|e),_,rfl⟩
    · exact Or.inl ⟨d,mem_univ _,rfl⟩
    exact Or.inr ⟨e,mem_univ _,rfl⟩
  rintro (⟨d,_,rfl⟩|⟨e,_,rfl⟩)
  · exact ⟨.inl d,mem_univ _,rfl⟩
  exact ⟨.inr e,mem_univ _,rfl⟩

theorem pushScoresTip (B : Tip H) (S V : Finset H) (s : H → ℕ)
    (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) (a : Scored H) :
    groupedTip B S V s (pushScores D h a) =
    ∑ v ∈ available D S,
      groupedTip B (S \ univ.image v) (V ∪ univ.image v) (record s (univ.image v) h) a := by
  let F := fun t : (Σ _ : D ↪ H,a.D ↪ H) =>
    B (V ∪ univ.image t.1 ∪ univ.image t.2) (a.apply t.2 (record s (univ.image t.1) h))
  calc
    _ = ∑ v ∈ available (D ⊕ a.D) S,F (separate v) := by
      change (∑ v ∈ available (D ⊕ a.D) S,B (V ∪ univ.image v) (a.apply (separate v).2
        (record s (univ.image (separate v).1) h))) = _
      apply sum_congr rfl
      intro v _
      rw [imageParts v,←union_assoc]
    _ = ∑ t ∈ (available (D ⊕ a.D) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by rw [slices,sum_sigma];rfl
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

def scoreQuote (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (Scored H → ℚ) → ℚ
  | 0,_,_,g => g noneScored
  | n+1,h,k,g =>
    if k=0 then g noneScored else
    match rule h k with
    | .stop => g noneScored
    | .draw =>
      ∑ v ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),((min v k : ℕ):ℚ)/k *
        scoreQuote rule n h (k-v) (fun d => g (pushScores Unit v d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (if k ≤ m*h then g (pushScores (Fin m) h noneScored) else
           scoreQuote rule n (lower h) (k-m*h) (fun d => g (pushScores (Fin m) h d)))
           / m.factorial
      else g noneScored

theorem linearQuote {Y : Type} (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (s : Finset Y) (g : Y → Scored H → ℚ) :
    scoreQuote rule n h k (fun d => ∑ i ∈ s,g i d) =
      ∑ i ∈ s,scoreQuote rule n h k (g i) := by
  induction n generalizing h k g with
  | zero => simp only [scoreQuote]
  | succ n ih =>
    simp only [scoreQuote]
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
      exact congrArg (_ * ·) (ih _ _ (fun i d => g i (pushScores Unit v d)))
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
          (ih _ _ (fun i d => g i (pushScores (Fin m) h d)))
      simp only [if_neg room]
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

variable (rule : ℕ → ℕ → Move) (B : Tip H)

theorem orderedTree (n h k : ℕ) (S V : Finset H) (s : H → ℕ) :
    priceTree rule B n h S k V s =
    scoreQuote rule n h k (groupedTip B S V s) := by
  induction n generalizing h k S V s with
  | zero => rw [priceTree,scoreQuote,stopTip]
  | succ n ih =>
    rw [priceTree,scoreQuote]
    by_cases empty : k=0
    · rw [if_pos empty,if_pos empty,stopTip]
    rw [if_neg empty,if_neg empty]
    cases rule h k with
    | stop => exact (stopTip _ _ _ _).symm
    | draw =>
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←mul_sum]
      simp_rw [pushScoresTip,pinSum,rangePin,sdiff_singleton_eq_erase,union_singleton,
        linearQuote,ih]
    | split c =>
      by_cases enough : k ≤ c*h
      · simp only [if_pos enough]
        rw [splitSets S c (fun U => if k ≤ U.card*h then B (V ∪ U) (record s U h)
          else priceTree rule B n (lower h) (S \ U) (k-U.card*h) (V ∪ U) (record s U h))]
        apply sum_congr rfl
        intro t _
        have cnt (v : Fin t ↪ H) : (univ.image v).card=t := by
          rw [card_image_of_injective _ v.injective,card_univ,Fintype.card_fin]
        rw [←sum_filter]
        by_cases e : k ≤ t*h
        · simp only [cnt,if_pos e,pushScoresTip,stopTip]
          all_goals rfl
        simp only [cnt,if_neg e,pushScoresTip,linearQuote,ih]
        all_goals rfl
      simp only [if_neg enough,stopTip]
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)

def rootTip (B : Terminal H) (S : Finset H) (a : Scored H) :=
  ∑ v ∈ available (Unit ⊕ a.D) S,B (some ((separate v).1 ()))
    (univ.image (separate v).2) (a.apply (separate v).2 (fun _ => 0))

theorem rootTipSum (B : Terminal H) (S : Finset H) (a : Scored H) :
    rootTip B S a =
      ∑ y ∈ S,groupedTip (B (some y)) (S.erase y) ∅ (fun _ => 0) a := by
  let F := fun t : (Σ _ : Unit ↪ H,a.D ↪ H) =>
    B (some (t.1 ())) (univ.image t.2) (a.apply t.2 (fun _ => 0))
  calc
    _ = ∑ v ∈ available (Unit ⊕ a.D) S,F (separate v) := rfl
    _ = ∑ t ∈ (available (Unit ⊕ a.D) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by
      rw [slices,sum_sigma,pinSum]
      simp only [F,groupedTip,empty_union,rangePin,sdiff_singleton_eq_erase]
      all_goals rfl

def plainTip (B : Terminal H) (S : Finset H) (a : Scored H) :=
  ∑ v ∈ available a.D S,B none (univ.image v) (a.apply v (fun _ => 0))

def contest (q z : ℕ) (d : Fin 4) (r : H → Choice) (s : Selection)
    (near far : Scored H → ℚ) :=
  let D := ∑ j,withheld d (r j)
  scoreQuote s.first s.depth 254 (Ordinary2754.Second.need q z (28+d.val+1) 512 - D) near +
  scoreQuote s.first s.depth 254 (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-D) far

theorem contestPrice (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (s : Selection) (B : Terminal H) :
    numerical q z d r b s B =
      contest q z d r s (plainTip B (common r b)) (rootTip B (common r b)) := by
  unfold numerical contest
  dsimp only
  apply congrArg₂ (· + ·)
  · rw [orderedTree]
    apply congrArg (scoreQuote _ _ _ _)
    funext a
    simp only [groupedTip,plainTip,empty_union,common]
  rw [show rootTip B (common r b) = _ from funext (rootTipSum B (common r b)),linearQuote]
  simp_rw [orderedTree]
  all_goals rfl
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)


abbrev Claim (H : Type) :=
  Option H → Finset H → (H → ℕ) → Wide.History2754.Plan H → Gain H

def widen (y : Option H) (S : Finset H) := match y with
  | none => S
  | some i => insert i S

variable (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (x : Row H 8) (s : Selection) (f : Claim H)

def auction : Terminal H := fun y S scores =>
  let U := widen y S
  ∑ e ∈ (retain7 q z r b m U d s.early s.fuel7 [0,1,2,3]).choices,
    e.2 * ∑ l ∈ (fine8 q z b x s.late s.fuel8).choices,l.2 * f y U scores e.1 l.1

def leftJob (a : Scored H) : Job a.D H := fun v =>
  f none (univ.image v) (a.apply v (fun _ => 0))

def rightJob (a : Scored H) : Job (Unit ⊕ a.D) H := fun v =>
  f (some ((separate v).1 ())) (univ.image v) (a.apply (separate v).2 (fun _ => 0))

theorem withRoot {D : Type} [Fintype D] (v : Unit ⊕ D ↪ H) :
    widen (some ((separate v).1 ())) (univ.image (separate v).2) = univ.image v := by
  have e : (separate v).1 = pin ((separate v).1 ()) :=
    Function.Embedding.ext fun i => by cases i;rfl
  conv_rhs => rw [imageParts,e,rangePin,singleton_union]
  rfl

def menuTotal {D : Type} [Fintype D] (job : Job D H) :=
  physicalMenus q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] job

theorem auctionPrice :
    numerical q z d r b s (auction q z d r b m x s f) =
    contest q z d r s
      (fun a => menuTotal q z d r b m x s (leftJob f a))
      (fun a => menuTotal q z d r b m x s (rightJob f a)) := by
  rw [contestPrice]
  have e : rootTip (auction q z d r b m x s f) (common r b) =
      fun a => menuTotal q z d r b m x s (rightJob f a) := by
    funext a
    unfold rootTip auction menuTotal physicalMenus rightJob
    apply sum_congr rfl
    intro v _
    dsimp only
    rw [withRoot]
  rw [e]
  rfl
end

variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness
variable {X : Type} [DecidableEq X]

theorem shelf (p : X → Path) (w : Path) (L : H → Finset X)
    (P : Finset (H → X)) (sub : P ⊆ Fintype.piFinset L)
    (E G : Finset (Wide.History2754.Plan H × ℚ))
    (low : ∀ e ∈ E,0 ≤ e.2) (late : ∀ g ∈ G,0 ≤ g.2)
    (W : (H → X) → ℚ) (zero : ∀ x,0 ≤ W x) :
    (∑ x ∈ P,(∑ e ∈ E,if Witness.kept (p ∘ x) w 28 e.1 then e.2 else 0) *
       ((∑ g ∈ G,if Witness.kept (p ∘ x) w 32 g.1 then g.2 else 0) * W x)) ≤
    ∑ e ∈ E,e.2 * ∑ g ∈ G,g.2 * ∑ x ∈ Fintype.piFinset (Wide.pairBox p L w (e.1,g.1)),W x := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  apply sum_le_sum
  intro g hg
  let test := fun x : H → X => Witness.kept (p ∘ x) w 28 e.1 ∧ Witness.kept (p ∘ x) w 32 g.1
  trans ∑ x ∈ P.filter test,e.2*(g.2*W x)
  · rw [sum_filter]
    apply sum_le_sum
    intro x _
    by_cases a : Witness.kept (p ∘ x) w 28 e.1 <;>
      by_cases b : Witness.kept (p ∘ x) w 32 g.1 <;> simp [test,a,b]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => mul_nonneg (low e he)
    (mul_nonneg (late g hg) (zero x)))
  intro x hx
  obtain ⟨h,a,b⟩ := mem_filter.mp hx
  exact Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mp (sub h) j,a j,b j⟩)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
