import Uniform2752InteriorBandValidSmall
import Uniform2752InteriorBandEmission

/-! Shape invariant for all emitted tariff terms. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

def Good (J : List ℕ) :=
  J.length ≤ 4 ∧ J.Pairwise (· ≤ ·) ∧ ∀ x ∈ J, x ∈ [1,2,4,8,16,32,64,128]

def GoodTerms (T : Terms) := ∀ t ∈ T, Good t.1

theorem good_append (J Ks : List ℕ) (len : J.length + Ks.length ≤ 4)
    (ord : J.Pairwise (· ≤ ·)) (pool : ∀ x ∈ J, x ∈ [1,2,4,8,16,32,64,128])
    (lo : ∀ x ∈ J, ∀ y ∈ Ks, x ≤ y) (good : Good Ks) : Good (J ++ Ks) := by
  refine ⟨by simpa using len,List.pairwise_append.mpr ⟨ord,good.2.1,lo⟩,?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (pool x) (good.2.2 x)

theorem good_cons {T : Terms} {J : List ℕ} {v : ℕ} (h : Good J) (g : GoodTerms T) :
    GoodTerms ((J,v) :: T) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  exact g t ht

theorem fold_invariant {X Y : Type} (p : X → Prop) (f : X → Y → X) (l : List Y)
    (a : X) (ha : p a) (step : ∀ x y, p x → y ∈ l → p (f x y)) : p (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih _ (step _ _ ha (by simp)) (fun x z h hz => step x z h (List.mem_cons_of_mem _ hz))

theorem good_leaf (K : Consts) (q left : ℕ) (T : Terms) (Ks : List ℕ)
    (start : GoodTerms T) (good : Good Ks) (big : ∀ x ∈ Ks, 32 ≤ x) :
    GoodTerms (leaf K q T Ks left) := by
  unfold leaf
  dsimp only
  refine fold_invariant GoodTerms _ _ _ start ?_
  intro A t ha ht
  obtain ⟨len,ord,pool⟩ := from_small _ ht
  have h := len.trans (degree K q left (Ks.foldl max 0) (4 - Ks.length))
  have cap := good.1
  refine good_cons (good_append _ _ (by omega) ord ?_ ?_ good) ha
  · intro x hx
    have h := pool x hx
    simp at h ⊢
    omega
  intro x hx y hy
  have a := pool x hx
  have b := big y hy
  simp at a
  omega

#print axioms good_leaf
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
