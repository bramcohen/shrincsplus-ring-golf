import LaneKey
import WordInjection
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
variable (i : Fin 31) (x : Phys) (seven : Bool) (t : Fin 14)
variable {A : Fin (load i) → Type} [∀ j,Fintype (A j)]
variable (G : ∀ j, A j → Vec) (P : ∀ j, A j → ℚ) (F : ∀ j, A j → Prop)
variable (S : Finset (Item i x)) (e : ∀ j, Path → Word → A j) (b : Fin (load i) → ℚ)

def embedWord (p : Item i x × Column i) := fun j => e j (paths i x p.1 j) (p.2 j)

structure LocalCover : Prop where
  priceNN : ∀ j a, 0 ≤ P j a
  rateNN : ∀ j, 0 ≤ b j
  recovers : ∀ j a, a ∈ S → ∀ c, c ∈ S → ∀ w u,
    e j (paths i x a j) w = e j (paths i x c j) u →
      blockKey i x t a j = blockKey i x t c j ∧ w=u
  grants : ∀ j a, a ∈ S → ∀ w,
    G j (e j (paths i x a j) w) = grant x (paths i x a j) (slotAt t) w
  outputs : ∀ j a, a ∈ S → ∀ w,
    F j (e j (paths i x a j) w) ↔ active x (paths i x a j) (t.val+1)
  price : ∀ j a, a ∈ S → ∀ w,
    chunkPrice x (paths i x a j) seven t/255 ≤ b j * P j (e j (paths i x a j) w)

variable (h : LocalCover i x seven t G P F S e b)
include h

theorem embedInjective (key : Set.InjOn (blockKey i x t) S) :
    Set.InjOn (embedWord i x e) (S ×ˢ (univ : Finset (Column i)) : Finset _) := by
  intro a ha c hc eq
  have m := (mem_product.mp ha).1
  have n := (mem_product.mp hc).1
  have id (j : Fin (load i)) := h.recovers j _ m _ n (a.2 j) (c.2 j) (congrFun eq j)
  exact Prod.ext (key m n (funext fun j => (id j).1)) (funext fun j => (id j).2)

theorem embedPoint (d : ℕ) (k : ℕ) (a : Item i x) (ha : a ∈ S)
    (out : (K x (paths i x a) (t.val+1)).card=k) (w : Column i) :
    sampleMass i x seven t a * effect t d (actualMax i x (paths i x a) (slotAt t) w) ≤
      (∏ j, b j) * (outcome P F k (embedWord i x e (a,w)) *
        effect t d (merge G (embedWord i x e (a,w)))) := by
  have v : outputs F (embedWord i x e (a,w)) = K x (paths i x a) (t.val+1) := by
    apply filter_congr
    intro j _
    exact h.outputs j a ha (w j)
  have r : merge G (embedWord i x e (a,w)) = actualMax i x (paths i x a) (slotAt t) w :=
    congrArg vectorMax (funext fun j => h.grants j a ha (w j))
  rw [outcome,v,if_pos out,r,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (jumpNN _ _)
  rw [measure,←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => div_nonneg (chunkNN _ _ _ _) (by norm_num))
    (fun j _ => h.price j a ha (w j))

theorem embedBound (z : Shifts 14) (k : ℕ) (key : Set.InjOn (blockKey i x t) S)
    (out : ∀ a∈S, (K x (paths i x a) (t.val+1)).card=k) :
    (∑ a ∈ S, localWeight x seven i a z t) ≤
      (∏ j, b j) * rankKernel t (z t) G P F k := by
  simp_rw [localExpansion]
  rw [rankMeasure,mul_sum]
  let f := fun y => (∏ j, b j) * (outcome P F k y * effect t (z t) (merge G y))
  have bound : (∑ p ∈ (S ×ˢ (univ : Finset (Column i))).image (embedWord i x e), f p) ≤ ∑ p, f p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ =>
      mul_nonneg (prod_nonneg (fun j _ => h.rateNN j)) (measureNN _ _ _ _ _ h.priceNN _ p))
  rw [sum_image (embedInjective _ _ _ _ _ _ _ _ _ _ h key)] at bound
  rw [sum_product] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro a ha
  exact sum_le_sum (fun w _ => embedPoint _ _ _ _ _ _ _ _ _ _ h _ k a ha (out a ha) w)

#print axioms embedBound
end
end Short2755.Primary.Trio.Track.Block
