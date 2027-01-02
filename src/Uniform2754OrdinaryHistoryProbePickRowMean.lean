import Uniform2754OrdinaryHistoryProbePickPhysical
import Uniform2754OrdinaryNumeric
import Uniform2754OrdinaryHistoryProbePickScore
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
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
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

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



def poolAt (p : X → Path) (w : Path) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :=
  if j ∈ V then (Z j).filter fun x =>
    if root=some j then markAt (p x) w (28+d.val) 0 0
    else scoreHit (p x) w d root.isSome (score j)
  else Z j

def offerAt (u : ℕ) (g : H → Status) (d : Fin 4) (M N : H → ℚ)
    (root : Option H) (score : H → ℕ) (j : H) (o : Option Wide.Ticket) (y : Bool) :=
  M j * (if root=some j then rootRate u (g j) d o y
    else scoreRate u (g j) d root.isSome (score j) o y) / N j

theorem poolSmaller (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :
    poolAt p w d Z root V score j ⊆ Z j := by
  unfold poolAt
  split
  · exact filter_subset _ _
  exact Subset.rfl

theorem poolSelected (hu : Width u) (hw : (w.site 0).val < u)
    (v : H → Status) (nz : ∀ j,(Z j).Nonempty)
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (v j))
    (g : H → Status) (M : H → ℚ) (d : Fin 4)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) (hj : j ∈ V) :
    SelectedGroup p w (poolAt p w d Z root V score j) u (g j) (M j) (N j)
      (offerAt u g d M N root score j) := by
  have pos : 0 < N j := lt_of_lt_of_le
    (Nat.cast_pos.mpr (card_pos.mpr (nz j))) (Paired.totalHistory hu hw (next j))
  refine ⟨d,?_⟩
  unfold poolAt
  rw [if_pos hj]
  by_cases h : root=some j
  · left
    refine ⟨fun a ha => ?_,fun o y => ?_⟩
    · simpa only [if_pos h] using (mem_filter.mp ha).2
    rw [offerAt,if_pos h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']
  right
  refine ⟨root.isSome,score j,fun a ha => ?_,fun o y => ?_⟩
  · simpa only [if_neg h] using (mem_filter.mp ha).2
  rw [offerAt,if_neg h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']

end Seam.Pool
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)

def fullBid : Claim H := fun y U score i t =>
  ∑ a ∈ Fintype.piFinset (Wide.pairBox p (Pool.poolAt p w d Z y U score) w (i,t)),
    Wide.finalValue w (p ∘ a)

def quoted : Terminal H := fun y V score =>
  avg fun x : Row H 8 => auction q z d r b m x s (fullBid d p w Z) y V score

def rawLate (a : H → Path) (U : Finset H) :=
  Repeated.laterMass s.early s.fuel7 q z d m r b a w U *
    nextBill a w (fun x => fine8 q z b x s.late s.fuel8)

theorem rawBound (y : Option H) (V : Finset H) (score : H → ℕ)
    (P : Finset (H → X))
    (sub : P ⊆ Fintype.piFinset (Pool.poolAt p w d Z y (widen y V) score)) :
    (∑ a ∈ P,rawLate q z d r b m s w (p ∘ a) (widen y V)) ≤
      quoted q z d r b m s p w Z y V score := by
  unfold rawLate nextBill quoted avg
  simp only [←mul_div_assoc,mul_sum,←sum_div]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  let E := Repeated.remaining s.early s.fuel7 q z d m r b (widen y V)
  let G := fine8 q z b x s.late s.fuel8
  have matchEarly (a : H → Path) :
      Repeated.laterMass s.early s.fuel7 q z d m r b a w (widen y V) =
        ∑ e ∈ E.choices,if Witness.kept a w 28 e.1 then e.2 else 0 := by
    unfold Repeated.laterMass
    apply sum_congr rfl
    intro e _
    split
    · rename_i h
      rw [if_pos (show Witness.kept a w 28 e.1 from h)]
    rename_i h
    rw [if_neg (show ¬ Witness.kept a w 28 e.1 from h)]
  simp_rw [matchEarly]
  exact shelf p w _ P sub E.choices G.choices E.low G.low
    (fun a => Wide.finalValue w (p ∘ a)) (fun a => Wide.finalNN w (p ∘ a))

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)


variable {P R : Finset (H → X)} {S V : Finset H} {score : H → ℕ}

theorem nearPool (sub : R ⊆ Fintype.piFinset Z)
    (ok : ValidGroup (fun a => nearHit (p ∘ a) w (28+d.val)) (common r b) R S V P score) :
    P ⊆ Fintype.piFinset (Pool.poolAt p w d Z none (widen none V) score) := by
  intro a ha
  refine Fintype.mem_piFinset.mpr (fun j => ?_)
  have z := Fintype.mem_piFinset.mp (sub (ok.subset ha)) j
  change a j ∈ Pool.poolAt p w d Z none V score j
  unfold Pool.poolAt
  by_cases hj : j ∈ V
  · rw [if_pos hj]
    refine mem_filter.mpr ⟨z,?_⟩
    rw [if_neg (by simp)]
    exact ok.hit a ha j hj
  rw [if_neg hj]
  exact z

theorem farPool (sub : R ⊆ Fintype.piFinset Z) (y : H)
    (ok : ValidGroup (fun a => farHit (p ∘ a) w (28+d.val)) ((common r b).erase y)
      (R.filter fun a => markAt ((p ∘ a) y) w (28+d.val) 0 0) S V P score) :
    P ⊆ Fintype.piFinset (Pool.poolAt p w d Z (some y) (widen (some y) V) score) := by
  intro a ha
  refine Fintype.mem_piFinset.mpr (fun j => ?_)
  obtain ⟨aR,hroot⟩ := mem_filter.mp (ok.subset ha)
  have z := Fintype.mem_piFinset.mp (sub aR) j
  change a j ∈ Pool.poolAt p w d Z (some y) (insert y V) score j
  unfold Pool.poolAt
  by_cases hj : j ∈ insert y V
  · rw [if_pos hj]
    refine mem_filter.mpr ⟨z,?_⟩
    by_cases h : y=j
    · subst j
      rw [if_pos rfl]
      exact hroot
    rw [if_neg (by simpa using h)]
    exact ok.hit a ha j (mem_insert.mp hj |>.resolve_left (Ne.symm h))
  rw [if_neg hj]
  exact z

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)


theorem finePopulation (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (valid : Wave.valid q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    (∑ a ∈ R,Witness.verifiedSuffix d w m (p ∘ a)) ≤
      numerical q z d r b s (quoted q z d r b m s p w Z) := by
  refine (combinedPrice (m:=m) (w:=w) (r:=r) (b:=b) s.early s.fuel7 (fun a => p ∘ a) R
    prior hq valid hx hy (fun x => fine8 q z b x s.late s.fuel8) s.first s.depth).trans ?_
  let F := fun P : Finset (H → X) => fun V => ∑ a ∈ P,rawLate q z d r b m s w (p ∘ a) V
  let B := quoted q z d r b m s p w Z
  let i := 28+d.val
  let U := common r b
  have small (S V P score)
      (ok : ValidGroup (fun a => nearHit (p ∘ a) w i) U R S V P score) :
      F P V ≤ 1 * B none V score := by
    rw [one_mul]
    exact rawBound q z d r b m s p w Z none V score P (nearPool d r b p w Z sub ok)
  have large (y : H) (S V P score)
      (ok : ValidGroup (fun a => farHit (p ∘ a) w i) (U.erase y)
        (R.filter fun a => markAt ((p ∘ a) y) w i 0 0) S V P score) :
      F P (insert y V) ≤ 1 * B (some y) V score := by
    rw [one_mul]
    exact rawBound q z d r b m s p w Z (some y) V score P (farPool d r b p w Z sub y ok)
  unfold totalBill numerical
  dsimp only
  apply add_le_add
  · rw [← one_mul (priceTree _ _ _ _ _ _ _ _)]
    exact priceTreeBound _ F _ 1 small _ _ _ ⟨by simp,by simp [U,common],Subset.refl _,by simp,by simp⟩
  apply sum_le_sum
  intro y _
  rw [← one_mul (priceTree _ _ _ _ _ _ _ _)]
  exact priceTreeBound _ (fun P V => F P (insert y V)) _ 1 (large y) _ _ _
    ⟨by simp,by simp [U,common],Subset.refl _,by simp,by simp⟩

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)


theorem unitQuote (rule : ℕ → ℕ → Move) (n h k : ℕ) (g : Scored H → ℚ) (c : ℚ) :
    scoreQuote rule n h k (fun a => g a / c) = scoreQuote rule n h k g / c := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih =>
    simp only [scoreQuote]
    by_cases e : k=0
    · simp only [if_pos e]
    simp only [if_neg e]
    cases rule h k with
    | stop => rfl
    | draw =>
      rw [sum_div]
      apply sum_congr rfl
      intro v _
      rw [ih _ _ (fun d => g (pushScores Unit v d)),mul_div_assoc]
    | split z =>
      by_cases room : k ≤ z*h
      · simp only [if_pos room]
        rw [sum_div]
        apply sum_congr rfl
        intro m _
        by_cases p : k ≤ m*h
        · simp only [if_pos p]
          ring
        simp only [if_neg p]
        rw [ih _ _ (fun d => g (pushScores (Fin m) h d))]
        ring
      simp only [if_neg room]

theorem meanQuote {Y : Type} [Fintype Y] (rule : ℕ → ℕ → Move) (n h k : ℕ)
    (g : Y → Scored H → ℚ) :
    scoreQuote rule n h k (fun a => avg (fun x => g x a)) =
      avg (fun x => scoreQuote rule n h k (g x)) := by
  unfold avg
  rw [unitQuote rule n h k (fun a => ∑ x,g x a),linearQuote rule n h k _ g]

theorem meanTip {Y : Type} [Fintype Y] (B : Y → Terminal H) (S : Finset H) (a : Scored H) :
    plainTip (fun y V s => avg (fun x => B x y V s)) S a = avg (fun x => plainTip (B x) S a) ∧
    rootTip (fun y V s => avg (fun x => B x y V s)) S a = avg (fun x => rootTip (B x) S a) := by
  unfold plainTip rootTip avg
  constructor <;> rw [←sum_div,sum_comm]

end Seam.Assignment

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)


theorem meanNumerical {Y : Type} [Fintype Y] (B : Y → Terminal H)
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run) (s : Selection) :
    numerical q z d r b s (fun y V t => avg (fun x => B x y V t)) =
      avg (fun x => numerical q z d r b s (B x)) := by
  let S := common r b
  have n := funext (fun a => (meanTip B S a).1)
  have f := funext (fun a => (meanTip B S a).2)
  simp_rw [contestPrice]
  rw [n,f]
  unfold contest
  dsimp only
  rw [meanQuote _ _ _ _ (fun x => plainTip (B x) S),
      meanQuote _ _ _ _ (fun x => rootTip (B x) S)]
  unfold avg
  rw [sum_add_distrib,add_div]

end Seam.Assignment

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)


theorem pricedPopulation (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (valid : Wave.valid q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    (∑ a ∈ R,Witness.verifiedSuffix d w m (p ∘ a)) ≤
      avg fun x : Row H 8 => contest q z d r s
        (fun a => menuTotal q z d r b m x s (leftJob (fullBid d p w Z) a))
        (fun a => menuTotal q z d r b m x s (rightJob (fullBid d p w Z) a)) := by
  refine (finePopulation q z d r b m s p w Z R sub prior hq valid hx hy).trans ?_
  unfold quoted
  rw [meanNumerical (fun x => auction q z d r b m x s (fullBid d p w Z))]
  simp_rw [auctionPrice]
  all_goals exact le_rfl

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
