import Uniform2754OrdinaryHistoryProbePickPopulation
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

#print axioms meanQuote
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

#print axioms meanNumerical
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

#print axioms pricedPopulation
end Seam.Assignment
end

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}

def columnRanks (q : Vector11) (b : PhysicalRanks.Column) : Seam.Ranks Vector11 :=
  ⟨Paths.ordinary,Paths.ordinary q,fun d => PhysicalRanks.word d.2.2.1,PhysicalRanks.word b.2.2.1⟩

theorem restoredEnd (a : Path) (c : PhysicalRanks.Column) :
    endAt (completePath a c) (PhysicalRanks.word c.2.2.1) = realize (a.site 44) c := by
  unfold endAt
  rw [unchangedSite a c le_rfl]
  rfl

theorem finalIff (w : Path) (a : H → Path) (u : H → Vector11) (q : Vector11)
    (b : PhysicalRanks.Column) (c : H → PhysicalRanks.Column) :
    finalEight w a ((fun i j => u j i),q) b c ↔
      terminal (columnRanks q b) (fun j => completePath (a j) (c j)) c u (completePath w b) := by
  unfold finalEight terminal
  dsimp only [columnRanks]
  apply and_congr
  · let v := fun j => completePath (a j) (c j)
    constructor
    · intro h t lo hi
      let i : Fin 8 := ⟨t-36,by omega⟩
      have h' := h i
      have e : 36 + i.val = t := by dsimp only [i];omega
      rw [e] at h'
      rcases h' with k|k
      · exact Or.inl k
      rcases k with k|k
      · exact Or.inl (visitedJoined _ _ _ _ k)
      exact Or.inr k
    intro h i
    rcases h (36+i.val) (by omega) (by omega) with k|k
    · exact Or.inl k
    exact Or.inr (Or.inr k)
  simp only [restoredEnd]

#print axioms finalIff
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


def unstrip (H : Type) : Strip H ≃ (H → Vector11) where
  toFun a j i := a i j
  invFun a i j := a j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem finalDraw [Fintype H] [DecidableEq H] (w : Path) (a : H → Path) :
    Flex.Wide.finalValue w a =
      avg (fun u : H → Vector11 => avg (fun q : Vector11 =>
        avg (fun c : H → PhysicalRanks.Column => avg (fun b : PhysicalRanks.Column =>
          Masks.ind (terminal (columnRanks q b)
            (fun j => completePath (a j) (c j)) c u (completePath w b)))))) := by
  unfold Flex.Wide.finalValue
  rw [avgProd,avgCongr (unstrip H)]
  apply congrArg avg
  funext u
  apply congrArg avg
  funext q
  change finalMean w a ((fun i j => u j i),q) = _
  simp only [finalMean,finalIff]

#print axioms finalDraw
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool
theorem goalSame (p q : Vector11) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44) :
    Paths.ordinary p t =
      Paths.ordinary (Function.update (Function.update q 9 (p 9)) 10 (p 10)) t := by
  by_cases h : t < 40
  · have e : t/4=(9:Fin 11).val := by change t/4=9;omega
    rw [Paths.ordinaryAt _ _ _ e,Paths.ordinaryAt _ _ _ e,
      Function.update_of_ne (by decide : (9:Fin 11) ≠ 10),Function.update_self]
  have e : t/4=(10:Fin 11).val := by change t/4=10;omega
  rw [Paths.ordinaryAt _ _ _ e,Paths.ordinaryAt _ _ _ e,Function.update_self]

theorem chooseRank (p q : Vector11) (b : PhysicalRanks.Column)
    (a : H → Path) (c : H → PhysicalRanks.Column) (u : H → Vector11) (w : Path) :
    terminal (columnRanks p b) a c u w ↔ terminal (futureRank q b (p 9) (p 10)) a c u w := by
  unfold terminal
  apply and_congr _ Iff.rfl
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro lo
  apply imp_congr_right
  intro hi
  unfold Contacts.Valid Contacts.GoodSend
  dsimp only [columnRanks,futureRank]
  rw [goalSame p q t lo hi]

theorem rankSumGoal (q : Vector11) (b : PhysicalRanks.Column)
    (a : H → Path) (c : H → PhysicalRanks.Column) (u : H → Vector11) (w : Path) :
    Reentry.avg (fun p : Vector11 => Masks.ind (terminal (columnRanks p b) a c u w)) =
    Reentry.avg (fun i : Fin 2025 => Reentry.avg (fun j : Fin 2025 =>
      Masks.ind (terminal (futureRank q b i j) a c u w))) := by
  let f := fun i j : Fin 2025 => Masks.ind (terminal (futureRank q b i j) a c u w)
  refine Eq.trans ?_ (Reentry.Uniform2754.HighSource.wordMean 9 10 (by decide) f)
  apply congrArg Reentry.avg
  funext p
  exact congrArg Masks.ind (propext (chooseRank p q b a c u w))

#print axioms rankSumGoal
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

theorem completedTarget (w : Path) (y z : List Bool) (b : PhysicalRanks.Column)
    (t : ℕ) (h : t ≤ 44) :
    (completePath (futurePath w y z false false) b).site t =
       (futurePath w y z b.1 b.2.1).site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    have u : t<44 := by omega
    simp only [completePath,futurePath,if_pos u]

theorem sameTarget (w : Path) (y z : List Bool) (b : PhysicalRanks.Column)
    (r : Seam.Ranks Vector11) (a : H → Path) (c : H → PhysicalRanks.Column)
    (u : H → Vector11) :
    terminal r a c u (completePath (futurePath w y z false false) b) ↔
      terminal r a c u (futurePath w y z b.1 b.2.1) := by
  apply and_congr
  · apply forall_congr'
    intro t
    apply imp_congr_right
    intro lo
    apply imp_congr_right
    intro hi
    have e : Sibling (completePath (futurePath w y z false false) b) t =
        Sibling (futurePath w y z b.1 b.2.1) t := by
      unfold Sibling
      rw [completedTarget _ _ _ _ _ hi.le]
      simp only [completePath,futurePath,if_pos hi]
    unfold Contacts.Valid Contacts.GoodSend
    rw [e]
  have e : endAt (completePath (futurePath w y z false false) b) r.last =
      endAt (futurePath w y z b.1 b.2.1) r.last := by
    unfold endAt
    rw [completedTarget _ _ _ _ _ le_rfl]
    rfl
  rw [e]

#print axioms sameTarget
end Seam.PhysicalSum
end

section
namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]

def lastEval (w : Path) (a : H → Path) (u : H → Vector11)
    (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column) (p : Vector11) :=
  Masks.ind (terminal (columnRanks p b) (fun j => completePath (a j) (c j)) c u (completePath w b))

def finalEval (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column)
    (j i : UnitRank) :=
  Masks.ind (terminal (futureRank q b i j) (fun j => completePath (a j) (c j)) c u
    (futurePath w y z b.1 b.2.1))

theorem atLast (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) (b : PhysicalRanks.Column) :
    Reentry.avg (lastEval (futurePath w y z false false) a u c b) =
      Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j)) := by
  unfold lastEval
  rw [rankSumGoal q,swapAvg]
  apply congrArg Reentry.avg
  funext j
  apply congrArg Reentry.avg
  funext i
  exact congrArg Masks.ind (propext (sameTarget w y z b _ _ _ _))

theorem stageRank (w : Path) (a : H → Path) (q : Vector11) (y z : List Bool)
    (u : H → Vector11) :
    Reentry.avg (fun p => Reentry.avg (fun c => Reentry.avg (fun b =>
      lastEval (futurePath w y z false false) a u c b p))) =
      Reentry.avg (fun c => Reentry.avg (fun b => Reentry.avg
        (fun j => Reentry.avg (finalEval w a q y z u c b j)))) := by
  rw [swapAvg]
  apply congrArg Reentry.avg
  funext c
  rw [swapAvg]
  exact congrArg Reentry.avg (funext (atLast w a q y z u c))

#print axioms stageRank
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]
def suffixTarget (w : Path) (q : Vector11) (a : H → Path)
    (s : SampleIndex) (u : H → Vector11) (c : H → PhysicalRanks.Column) :=
  Masks.ind (terminal (routed (futureRouting q) s) (fun j => completePath (a j) (c j)) c u
    (Pool.target (futureTargets w q) s))

theorem avgPrice (g : SampleIndex → ℚ) :
    Reentry.avg g = ∑ s,Pool.scale 0 * g s := by
  have h := samplesSum
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [Reentry.avg,←mul_sum,div_eq_iff (show (Fintype.card SampleIndex:ℚ) ≠ 0 from
      left_ne_zero_of_mul_eq_one h)]
  rw [mul_comm _ (Fintype.card SampleIndex:ℚ),←mul_assoc,h,one_mul]

theorem suffixRotate (w : Path) (q : Vector11) (a : H → Path)
    (u : H → Vector11) (c : H → PhysicalRanks.Column) :
    Reentry.avg (fun s : SampleIndex => suffixTarget w q a s u c) =
      Reentry.avg (fun y : ↥(Tree.words 4) => Reentry.avg (fun z : ↥(Tree.words 4) =>
        Reentry.avg (fun b => Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j))))) := by
  rw [avgProd]
  apply congrArg Reentry.avg
  funext y
  rw [avgProd]
  apply congrArg Reentry.avg
  funext z
  rw [avgProd]
  apply congrArg Reentry.avg
  funext b
  rw [avgProd]
  rfl

#print axioms suffixRotate
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial PhysicalRanks Paired
variable {H : Type}


open Pool

variable [Fintype H] [DecidableEq H]

theorem fourAvg {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℚ) :
    Reentry.avg (fun a => Reentry.avg (fun b => Reentry.avg (fun c => Reentry.avg (g a b c)))) =
      Reentry.avg (fun c => Reentry.avg (fun d => Reentry.avg (fun a => Reentry.avg
        (fun b => g a b c d)))) := by
  have h := swapAvg (fun x : A × B => fun y : C × D => g x.1 x.2 y.1 y.2)
  simp only [avgProd] at h
  exact h

theorem suffixAverage (w : Path) (q : Vector11) (a : H → Path) :
    Reentry.avg (fun y : ↥(Tree.words 4) => Reentry.avg (fun z : ↥(Tree.words 4) =>
      Flex.Wide.finalValue (futurePath w y z false false) a)) =
      ∑ s,Pool.scale 0 * Reentry.avg (fun u => Reentry.avg (suffixTarget w q a s u)) := by
  rw [←avgPrice]
  conv_rhs => rw [swapAvg]
  have g (u : H → Vector11) :
      Reentry.avg (fun s => Reentry.avg (suffixTarget w q a s u)) =
      Reentry.avg (fun c => Reentry.avg (fun s => suffixTarget w q a s u c)) :=
    swapAvg _
  simp_rw [g,suffixRotate]
  rw [← fourAvg (fun (y z : ↥(Tree.words 4)) u c =>
    Reentry.avg (fun b => Reentry.avg (fun j => Reentry.avg (finalEval w a q y z u c b j))))]
  apply congrArg Reentry.avg
  funext y
  apply congrArg Reentry.avg
  funext z
  rw [finalDraw]
  exact congrArg Reentry.avg (funext (stageRank w a q y z))

#print axioms suffixAverage
end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H]
def uniformRank (_ : Vector11) : ℚ := 1 / Fintype.card Vector11

def outfits (T : H → Finset X) :=
  Fintype.piFinset fun j => (T j ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
    (univ : Finset Vector11)

def bundleAt (a : H → X) (u : H → Vector11) (c : H → PhysicalRanks.Column) :
    H → Rest X := fun j => ((a j,c j),u j)

theorem uniformAtoms (T : H → Finset X)
    (f : (H → X) → (H → Vector11) → (H → PhysicalRanks.Column) → ℚ) :
    (∑ a ∈ Fintype.piFinset T, Reentry.avg (fun u => Reentry.avg (f a u))) =
      ∑ y ∈ outfits T,(∏ j,uniformRank (y j).2 / 1020) *
        f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2) := by
  let g := fun y : H → Rest X => (∏ j,uniformRank (y j).2 / 1020) *
    f (fun j => (y j).1.1) (fun j => (y j).2) (fun j => (y j).1.2)
  let D := (H → X) × (H → Vector11) × (H → PhysicalRanks.Column)
  let z : Finset D := Fintype.piFinset T ×ˢ univ ×ˢ univ
  trans ∑ x ∈ z,g (bundleAt x.1 x.2.1 x.2.2)
  · unfold Reentry.avg
    dsimp only [z]
    rw [sum_product]
    apply sum_congr rfl
    intro a _
    rw [sum_product,sum_div]
    apply sum_congr rfl
    intro u _
    rw [sum_div,sum_div]
    apply sum_congr rfl
    intro c _
    simp only [g,bundleAt,uniformRank,prod_const,card_univ,Fintype.card_fun,
      PhysicalRanks.cardColumn,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    ring
  refine sum_bij (fun x _ => bundleAt x.1 x.2.1 x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [outfits,Fintype.mem_piFinset,bundleAt,mem_product,mem_univ,and_true]
    exact Fintype.mem_piFinset.mp (mem_product.mp hx).1
  · rintro ⟨a,u,c⟩ _ ⟨e,v,b⟩ _ h
    exact Prod.ext (funext fun j => congrArg (fun t : Rest X => t.1.1) (congrFun h j))
      (Prod.ext (funext fun j => congrArg Prod.snd (congrFun h j))
      (funext fun j => congrArg (fun t : Rest X => t.1.2) (congrFun h j)))
  intro y hy
  refine ⟨(fun j => (y j).1.1,fun j => (y j).2,fun j => (y j).1.2),?_,rfl⟩
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
    (mem_product.mp (mem_product.mp (Fintype.mem_piFinset.mp hy j)).1).1,
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H]
    (e : N ⊕ Fin n ≃ H) (T : H → Finset X)

def onCenter (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : N → Rim.Draw Vector11 :=
  fun j => ((y (e (.inl j))).1.2,(y (e (.inl j))).2)
def centerPaths (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : N → X :=
  fun j => (y (e (.inl j))).1.1
def onOther (e : N ⊕ Fin n ≃ H) (y : H → Rest X) : Fin n → Rest X :=
  fun j => y (e (.inr j))
def divided (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :=
  (onCenter e y,centerPaths e y,onOther e y)

theorem byLabels (f : (N → Rim.Draw Vector11) → (N → X) → (Fin n → Rest X) → ℚ) :
    (∑ y ∈ outfits T,f (onCenter e y) (centerPaths e y) (onOther e y)) =
      ∑ d : N → Rim.Draw Vector11,∑ x ∈ Fintype.piFinset (fun j => T (e (.inl j))),
      ∑ u ∈ outfits (fun j => T (e (.inr j))),f d x u := by
  let A := Fintype.piFinset (fun j => T (e (.inl j)))
  let B := outfits (fun j => T (e (.inr j)))
  trans ∑ t ∈ (univ : Finset (N → Rim.Draw Vector11)) ×ˢ A ×ˢ B,f t.1 t.2.1 t.2.2
  · refine sum_bij (fun y _ => divided e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      have h := Fintype.mem_piFinset.mp hy
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => (mem_product.mp (mem_product.mp (h (e (.inl i)))).1).1),
        Fintype.mem_piFinset.mpr (fun i => h (e (.inr i)))⟩⟩
    · intro y _ z _ h
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      cases i with
      | inl i =>
        have a := congrFun (congrArg Prod.fst h) i
        have b := congrFun (congrArg (fun t => t.2.1) h) i
        exact Prod.ext (Prod.ext b (congrArg (fun t : Rim.Draw Vector11 => t.1) a)) (congrArg (fun t : Rim.Draw Vector11 => t.2) a)
      | inr i => exact congrFun (congrArg (fun t => t.2.2) h) i
    rintro ⟨d,x,u⟩ h
    obtain ⟨hx,hu⟩ := mem_product.mp (mem_product.mp h).2
    let y := Sum.elim (fun j => ((x j,(d j).1),(d j).2)) u
    refine ⟨y ∘ e.symm,?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [Function.comp_apply,e.symm_apply_apply]
      cases i with
      | inl i =>
        simp only [y,Sum.elim_inl,mem_product,mem_univ,and_true]
        exact Fintype.mem_piFinset.mp hx i
      | inr i => exact Fintype.mem_piFinset.mp hu i
    apply Prod.ext
    · funext i
      simp [divided,onCenter,y]
    apply Prod.ext
    · funext i
      simp [divided,centerPaths,y]
    funext i
    simp [divided,onOther,y]
  rw [sum_product]
  apply sum_congr rfl
  intro d _
  rw [sum_product]
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
