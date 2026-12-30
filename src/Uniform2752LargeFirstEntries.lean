import Uniform2752LargeFirstContact

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Entry where
  pay : FirstState → FirstState → Fin 15 → ℚ
  pos : ∀ i j u, 0 ≤ pay i j u

namespace Entry
variable (T : Entry) (k : Fin 3) (z : Fin 11) (p e : ℕ)

def cut (high : Bool) (i j : FirstState) (u : Fin 15) : ℚ :=
  if localCap k e z i j u ∧ (high = true ∨ localCap k p z i j u)
  then T.pay i j u else 0

def layer : Layer FirstState where
  common i j := ∑ u, T.cut k z p e false i j u
  extra i j := ∑ u, if localCap k p z i j u then 0 else T.cut k z p e true i j u
  common_nonneg i j := sum_nonneg fun u _ => by
    unfold cut
    split
    · exact T.pos i j u
    · exact le_rfl
  extra_nonneg i j := sum_nonneg fun u _ => by
    unfold cut
    split_ifs <;> first | exact le_rfl | exact T.pos i j u

theorem layer_sum (b : Bool) (i j : FirstState) :
    ∑ u, T.cut k z p e b i j u = matrix (T.layer k z p e) b i j := by
  cases b
  · simp [matrix,layer]
  · simp only [matrix,layer,if_true,← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases a : localCap k p z i j u <;> simp [cut,a]

theorem cut_test (b : Bool) (i j : FirstState) (u : Fin 15) :
    T.cut k z p e b i j u =
      if localCap k (if b then e else p) z i j u then T.cut k z p e true i j u else 0 := by
  cases b <;> by_cases a : localCap k p z i j u <;>
    by_cases c : localCap k e z i j u <;> simp [cut,a,c]
end Entry

def buildPiece (k : Fin 3) (z : Fin 11) (p e : ℕ) (x y : Entry) : Pieces FirstState (Fin 15) where
  block := ⟨x.layer k z p e,y.layer k z p e⟩
  x := x.cut k z p e
  y := y.cut k z p e
  normal := x.layer_sum k z p e
  changed := y.layer_sum k z p e

theorem built_filters (k : Fin 3) (p e : ℕ) (x y : Fin 11 → Entry) (b : Bool) :
    FiltersAt k (fun z => buildPiece k z p e (x z) (y z)) b (if b then e else p) :=
  fun z i j u => ⟨(x z).cut_test k z p e b i j u,(y z).cut_test k z p e b i j u⟩

#print axioms built_filters
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
