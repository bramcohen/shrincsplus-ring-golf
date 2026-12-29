import Uniform2752InteriorBandNeedBound
import Uniform2752InteriorBandLongNeed
import Uniform2752InteriorBandEncodedCover

/-! Use the reference menu threshold on short profiles and
the depth-two threshold on all other physical profiles. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
open Finset Large Large.Ref
open Uniform2752InteriorBandSieveShortRef (capsOf)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000

def required (K : ℕ → ℕ) (q : ℕ) (A : Finset Arc) :=
  if A.card ≤ 5 ∧ (missing A).card ≤ 36 then (need (capsOf q K) A).toNat
  else 4*(missing A).card - (capsOf q K).getD 0 0 / 4 - 4 * eta (gaps A)

theorem required_le (K : ℕ → ℕ) {q : ℕ} (hq : q ≤ 28) {A : Finset Arc} (valid : Profile.Valid A) :
    required K q A ≤ demand K q (fun h => (resid h (gaps A)).card) - 4 * eta (gaps A) := by
  unfold required
  split
  · exact need_bound valid hq K
  exact long_need A hq K

variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)
  {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {A : Finset Arc}

theorem reference_cover (j : ℕ) (hj : j ≤ 27) (hq : Fintype.card H ≤ 28)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (ha : A ∈ a.sets) (eq : covered A = covered (pool f p (j+1))) (valid : Profile.Valid A)
    (legal : a.k A = 0 ∨ 8 * (a.k A-1) < required K (Fintype.card H) A)
    (cells : a.G A = gaps A)
    (den : a.denom A = denominator (required K (Fintype.card H) A) (a.k A))
    (incl : supported (a.k A) (occupied f p (j+1)) ⊆ a.lists A)
    (seen : ι → Prop) (large : ∀ i ∈ a.fixed A, seen i)
    (small : ∀ i : Fin n, ∀ u ∈ occupied f p (j+1), ∀ m : Fin (n+1), ∀ r : Fin n,
      Small.inside u → seen (a.enc.tag ((i,u),m,r))) :
    1 ≤ ∑ m ∈ a.markers, if ∀ i ∈ m, seen i then a.coeff m else 0 :=
  a.physical j hj joined unseen K known ha eq _ (required_le K hq valid)
    legal cells den incl seen large small

#print axioms reference_cover
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
