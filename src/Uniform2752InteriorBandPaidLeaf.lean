import Uniform2752InteriorBandLeaf
import Uniform2752InteriorBandEmission
import Uniform2752InteriorBandListed

/-! Coverage of a leaf with the small terms actually emitted by
the tariff. Missing zero-mass supports cost nothing. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff Uniform2752InteriorBandValue
open scoped Classical
set_option autoImplicit false

variable {X : Type} (w : X → ℕ) (K : Consts) (q : ℕ)
  (c : Finset X → ℚ) (U : Finset X)

def Paid (emit : Terms → Terms) := ∀ m ⊆ U, m.card ≤ 4 → ∀ J v, represents w m J →
  (∀ T, (J,v) ∈ emit T) → (v : ℚ) / K.weight ≤ c m

theorem paid_leaf (hu : 0 < K.weight) (c0 : ∀ m ⊆ U, 0 ≤ c m)
    (B S : Finset X) (sep : Disjoint S B) (sub : B ∪ S ⊆ U)
    (Ks : List ℕ) (rep : represents w B Ks) (len : Ks.length = B.card) (size : B.card ≤ 4)
    (left : ℕ) (pos : 0 < left) (enough : left ≤ ∑ x ∈ S, w x)
    (pool : ∀ x ∈ S, w x ∈ [1,2,4,8,16,32])
    (fits : ∀ b, (S.filter fun y => w y = b).card ≤ W b)
    (paid : Paid w K c U (fun T => Uniform2752InteriorBandTariff.leaf K q T Ks left)) :
    1 ≤ ∑ m ∈ U.powerset, c m := by
  let d := choose K q left (Ks.foldl max 0) (4 - Ks.length)
  have limit : d ≤ 4 - Ks.length := Loop.degree _ _ _ _ _
  refine leaf w d S B sep left K.weight pos hu enough U.powerset c
    (fun m hm => c0 m (mem_powerset.mp hm)) ?_
  intro A hA
  obtain ⟨ha,ad⟩ := mem_filter.mp hA
  have a := mem_powerset.mp ha
  have m := (union_subset_union (Subset.refl B) a).trans sub
  refine ⟨mem_powerset.mpr m,?_⟩
  by_cases z : mass w d A = 0
  · have p := pow_pos pos d
    have e : cdiv 0 (left^d) = 0 := by
      unfold cdiv
      exact Nat.div_eq_of_lt (by omega)
    simpa [z,e] using c0 (B ∪ A) m
  obtain ⟨J,ja,listedA⟩ := listed w A d ad (fun x hx => pool x (a hx))
    (fun b => (card_le_card (filter_subset_filter _ a)).trans (fits b)) (Nat.pos_of_ne_zero z)
  have aj := combine w A ja rep (sep.mono_left a)
  rw [union_comm] at aj
  exact paid _ m (card_union_le _ _ |>.trans (by omega)) _ _ aj
    (fun T => Loop.leaf_mem K q T Ks left rfl listedA)

#print axioms paid_leaf
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
