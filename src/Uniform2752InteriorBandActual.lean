import Uniform2752InteriorBandGridCover
import Uniform2752InteriorBandSumBound

/-! Actual ordinary marker family and coefficients. A shape is
charged the largest numerator listed for its weight counts. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false

def vector (J : List ℕ) : Counts := fun i => J.count (Grid.width i)
def keys (T : Terms) := T.toFinset.image (fun t => vector t.1)
def num (T : Terms) (b : Counts) :=
  (T.toFinset.filter fun t => vector t.1 = b).sup Prod.snd

def coeff (u : ℕ) (T : Terms) (b : Counts) : ℚ := (num T b : ℚ) / u

theorem coeff_nonneg (u : ℕ) (T : Terms) (b : Counts) : 0 ≤ coeff u T b := by
  unfold coeff
  positivity

theorem coeff_ge {T : Terms} {J : List ℕ} {v : ℕ} (h : (J,v) ∈ T) (u : ℕ) :
    (v : ℚ) / u ≤ coeff u T (vector J) := by
  have hm : (J,v) ∈ T.toFinset.filter (fun t => vector t.1 = vector J) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩
  have le : v ≤ num T (vector J) :=
    le_sup (f := Prod.snd) hm
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)

variable {X : Type} (k : X → Key) (S : Finset X)

def family (T : Terms) :=
  S.powerset.filter fun m => antichain k m ∧ m.card ≤ 4 ∧ shape k m ∈ keys T

theorem vector_eq {m : Finset X} {J : List ℕ} (rep : Words.represents (weight k) m J) :
    vector J = shape k m := by
  funext i
  rw [vector,rep]
  apply congrArg Finset.card
  ext x
  simp [part,weight,Grid.injective_width.eq_iff]

theorem actual_cover (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Consts) (q left : ℕ) (hu : 0 < K.weight)
    (check : Words.complete K q left = true)
    (occupied : Finset X) (sub : occupied ⊆ S)
    (enough : left ≤ (occupied.biUnion (Grid.segment ∘ k)).card) :
    let T := polynomial K q left
    1 ≤ ∑ m ∈ (family k S T).filter (fun m => m ⊆ occupied), coeff K.weight T (shape k m) := by
  intro T
  refine grid_cover validAt inj K q left hu check (family k S T)
    (fun m => coeff K.weight T (shape k m)) (fun m _ => coeff_nonneg _ _ _) ?_ occupied sub enough
  intro m hm anti size J v rep mem
  have e := vector_eq k rep
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr hm,anti,size,?_⟩,?_⟩
  · exact mem_image.mpr ⟨(J,v),List.mem_toFinset.mpr mem,e⟩
  rw [← e]
  exact coeff_ge mem _

#print axioms actual_cover
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
