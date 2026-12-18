import Uniform2754HighSourceMoment
import Alias29Alphabet

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset _root_.Alias29.Alphabet
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 50000

def topValue (i : ℕ) := digit (word top i) 0

theorem digitCounts : ∀ i : Fin 8, ((range 255).filter (fun j => topValue j = i.val)).card =
    topHist i.val := by decide +kernel

theorem digitSum (f : ℕ → ℕ) :
    (∑ j ∈ range 255, f (topValue j)) = ∑ i ∈ range 8, topHist i * f i := by
  have h : ∀ j ∈ range 255, topValue j ∈ range 8 := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (topOK j (mem_range.mp hj)).1)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro i hi
  rw [← digitCounts ⟨i,mem_range.mp hi⟩]
  have e : ∀ t : Finset ℕ, t.card * f i = ∑ _ ∈ t, f i := by intro t; simp [nsmul_eq_mul]
  rw [e]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem initialTop (u q j : ℕ) :
    (∑ i ∈ range 255, splitMoment q j (priorCount topHist (topValue i)) ((u-1)*510)) =
    initialClosed topHist 8 u q j := by
  rw [←initialEq,initialNumerator,topTotal]
  exact digitSum (fun d => splitMoment q j (priorCount topHist d) ((u-1)*510))

def noncentral (u t : ℕ) : ℚ :=
  let l := 2^t
  if 1024 < u*l then
    (2048:ℚ) * (((u*l+2048)/2049-l/2049 : ℕ) : ℚ) / ((l*(u-1) : ℕ) : ℚ)
  else 0

def degreeScale (k t : ℕ) := max 1 (noncentral (16*2^k) (max t 11))

theorem scaleBase : ∀ k : Fin 3, ∀ t : Fin 47,
    noncentral (16*2^k.val) t.val ≤ degreeScale k.val t.val := by decide +kernel

theorem scaleStep : ∀ k : Fin 3, ∀ t : Fin 46,
    degreeScale k.val (t.val+1) ≤ degreeScale k.val t.val := by decide +kernel

theorem scaleLate : ∀ k : Fin 3, ∀ t : Fin 47,
    19 ≤ t.val → degreeScale k.val t.val = 1 := by decide +kernel

theorem scaleCovers (k : Fin 3) {t s : ℕ} (lo : t≤s) (hi : s≤46) :
    noncentral (16*2^k.val) s ≤ degreeScale k.val t := by
  refine (scaleBase k ⟨s,by omega⟩).trans ?_
  change degreeScale k.val s ≤ degreeScale k.val t
  induction s,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih => exact (scaleStep k ⟨s,by omega⟩).trans (ih (by omega))
#print axioms initialTop
#print axioms scaleCovers
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
