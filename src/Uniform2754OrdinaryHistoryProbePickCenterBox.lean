import Uniform2754OrdinaryHistoryProbePickRowMean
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

end Seam.PhysicalSum
end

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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H]
def localValue (s : SampleIndex) (q : Vector11) (w : Path) (p : X → Path)
    (d : N → Rim.Draw Vector11) (x : N → X) (z : Fin n → Rest X) :=
  if labeled (routed (futureRouting q) s) (fun u => (d u).1) (fun u => (d u).2)
    p (Pool.target (futureTargets w q) s) x (fun k => ((z k).1.1,(z k).1.2,(z k).2)) then (1:ℚ) else 0

theorem localValueEq (s : SampleIndex) (q : Vector11) (w : Path) (p : X → Path)
    (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :
    suffixTarget w q (fun j => p (y j).1.1) s (fun j => (y j).2) (fun j => (y j).1.2) =
    localValue s q w p (onCenter e y) (centerPaths e y) (onOther e y) := by
  let r := routed (futureRouting q) s
  let t := Pool.target (futureTargets w q) s
  let a := fun j => completePath (p (y j).1.1) (y j).1.2
  let c := fun j => (y j).1.2
  let u := fun j => (y j).2
  have h := relabel e.surjective r a c u t
  have lift {Y : Type} (f : H → Y) :
      f ∘ e = Sum.elim (fun i => f (e (.inl i))) (fun j => f (e (.inr j))) := by
    funext i
    cases i <;> rfl
  rw [lift,lift,lift] at h
  unfold suffixTarget localValue Masks.ind
  exact if_congr h.symm rfl rfl

theorem splitMass (e : N ⊕ Fin n ≃ H) (y : H → Rest X) :
    (∏ j,uniformRank (y j).2 / 1020) = Rim.drawMass uniformRank (onCenter e y) *
      (∏ k,uniformRank (onOther e y k).2 / 1020) := by
  rw [←Equiv.prod_comp e (fun j => uniformRank (y j).2 / 1020),Fintype.prod_sum_type]
  rfl

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H] (e : N ⊕ Fin n ≃ H)
    (T : H → Finset X) (C : N → Center.Row p w)
    (cost : ∀ j,T (e (.inl j))=(C j).pool)

include cost in
theorem withinSlice (q : Vector11) (s : SampleIndex) :
    (∑ x ∈ Fintype.piFinset T,Reentry.avg fun u => Reentry.avg (suffixTarget w q (p ∘ x) s u)) =
      ∑ d : N → Rim.Draw Vector11,Rim.drawMass uniformRank d *
      ∑ x ∈ Center.pool C,∑ y ∈ outfits (fun j => T (e (.inr j))),
        (∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y := by
  rw [uniformAtoms T (fun x => suffixTarget w q (p ∘ x) s)]
  let f := fun d : N → Rim.Draw Vector11 => fun x : N → X => fun y : Fin n → Rest X =>
    Rim.drawMass uniformRank d * ((∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y)
  trans ∑ y ∈ outfits T,f (onCenter e y) (centerPaths e y) (onOther e y)
  · apply sum_congr rfl
    intro y _
    rw [splitMass e y,mul_assoc]
    exact congrArg (fun z => Rim.drawMass uniformRank (onCenter e y) *
      ((∏ k,uniformRank (onOther e y k).2 / 1020)*z)) (localValueEq s q w p e y)
  rw [byLabels]
  simp only [f,mul_sum,cost,Center.pool]

include cost in
theorem meanSlice (q : Vector11) :
    (Reentry.avg fun y : ↥(Tree.words 4) => Reentry.avg fun z : ↥(Tree.words 4) =>
       ∑ x ∈ Fintype.piFinset T,Wide.finalValue (futurePath w y z false false) (p ∘ x)) =
      sliceCost uniformRank C q (fun j => T (e (.inr j))) := by
  have cross {A B : Type} [Fintype A] (S : Finset B) (f : A → B → ℚ) :
      (Reentry.avg fun t => ∑ j ∈ S,f t j) = ∑ j ∈ S,Reentry.avg (fun t => f t j) := by
    unfold Reentry.avg
    rw [sum_comm,sum_div]
  conv_lhs =>
    enter [1,y]
    rw [cross]
  rw [cross]
  simp_rw [suffixAverage _ q]
  rw [sum_comm]
  unfold sliceCost
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,withinSlice e T C cost]
  simp only [mul_sum,localValue,outfits,mul_assoc]

end Seam.PhysicalSum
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



open Full2754.Positive
theorem aheadFrame (w : Path) (y z : List Bool) (i : ℕ) (lo : i < 36) :
    Reentry.Partial.frame (futurePath w y z false false) i = Reentry.Partial.frame w i := by
  have h : (futurePath w y z false false).dir i = w.dir i := by
    simp only [futurePath,if_pos lo]
  simp only [Reentry.Partial.frame,Sibling,h,through36 _ _ _ _ _ _ lo.le]

theorem aheadKeep (w : Path) (y z : List Bool) (i : ℕ) (lo : i ≤ 32) (a : Path) (u : Wide.Ticket) :
    u.keeps i a (futurePath w y z false false) ↔ u.keeps i a w := by
  simp only [Wide.Ticket.keeps,inGroup,aheadFrame w y z (i+u.d.val) (by omega)]

theorem aheadPool (w : Path) (y z : List Bool) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) :
    poolAt p (futurePath w y z false false) d Z root V score = poolAt p w d Z root V score := by
  funext j
  unfold poolAt
  by_cases h : j ∈ V
  · rw [if_pos h,if_pos h]
    ext a
    rw [mem_filter,mem_filter]
    simp only [scoreHit,stripHit,markAt,aheadFrame w y z (28+d.val) (by omega)]
  rw [if_neg h,if_neg h]

theorem aheadBox (w : Path) (y z : List Bool) (Z : H → Finset X) (o : Wide.Bids H) :
    Wide.pairBox p Z (futurePath w y z false false) o = Wide.pairBox p Z w o := by
  funext j
  simp only [Wide.pairBox,aheadKeep w y z 28 (by decide),aheadKeep w y z 32 le_rfl]

end Seam.Pool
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



open Assignment
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
theorem untouched (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b) :
    j ∉ firstOwners r b y ∧ j ∉ univ.image (Assignment.front r b y).2 ∧
    j ∉ univ.image (back r b y) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inl i)).property)
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inr i)).property)
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact outside (acceptsLate r b y i)

theorem centerBox (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b)
    (root : Option H) (score : H → ℕ) (i : E → Wide.Ticket) (t : G → Wide.Ticket) :
    Wide.pairBox p (poolAt p w d Z root (firstOwners r b y) score) w
      (Assignment.both r b y i t) j = Z j := by
  obtain ⟨a,u,v⟩ := untouched y j outside
  have base : poolAt p w d Z root (firstOwners r b y) score j = Z j := if_neg a
  ext x
  rw [Wide.pairBox,mem_filter,base]
  simp [Assignment.both,remote _ _ _ u,remote _ _ _ v]

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
