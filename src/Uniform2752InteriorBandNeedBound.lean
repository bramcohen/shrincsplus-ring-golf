import Uniform2752InteriorBandImageBound
import Uniform2752InteriorBandMandatoryRef
import Uniform2752InteriorBandShortItem

/-! The exact reference demand of a short completion can be
used as the physical small-marker budget. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (capsOf)
set_option autoImplicit false
set_option maxRecDepth 8000

theorem need_bound {S : Finset Arc} (valid : Profile.Valid S)
    {q : ℕ} (hq : q ≤ 28) (K : ℕ → ℕ) :
    (need (capsOf q K) S).toNat ≤ demand K q (fun h => (resid h (gaps S)).card) -
      4 * Small.eta (gaps S) := by
  have ends : Small.eta (gaps S) = Uniform2752InteriorBandSieveBinsRef.eta
      (Profile.profile S).a (Profile.profile S).z := Profile.ends valid.2.1
  rw [ends]
  unfold need
  apply mandatory_le hq K
  intro k hk
  exact images_bound valid hk

#print axioms need_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
