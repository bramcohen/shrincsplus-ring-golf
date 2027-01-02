import Uniform2754OrdinaryHistoryProbePickSelected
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
end

section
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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
