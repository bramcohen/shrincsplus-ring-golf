import Uniform2752LargeFirstReadExactCaps
import Uniform2752LargeFirstReadExactCeil
import Uniform2752LargeFirstReadExactImages
import Uniform2752InteriorBandRequired
import Uniform2752LargeFirstPlan

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf)
open Small.FirstBooks
open Reentry.LargePort.FirstCover

theorem need29 {S : Finset Arc} (valid : Profile.Valid S) :
    (need (capsOf 29 Q29.K) S).toNat =
      Small.windowDemand (C 29) S - 4 * Small.eta (gaps S) := by
  have ends : Small.eta (gaps S) = Uniform2752InteriorBandSieveBinsRef.eta
      (Profile.profile S).a (Profile.profile S).z := Profile.ends valid.2.1
  rw [ends]
  exact mandatory_exact _ _ (C 29) (fun h => (resid h (gaps S)).card) _
    book29_cap (fun _ hk => images_exact valid hk)

theorem required29 {xs : List Arc} (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) :
    requiredCells 29 xs = Small.FirstLists.required Q29.K 29 xs.toFinset := by
  have eq : (gaps xs.toFinset).card = (missing xs.toFinset).card * 4 := depth_nine _
  have size : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nodup
  have short : (gaps xs.toFinset).card ≤ 144 ↔ (missing xs.toFinset).card ≤ 36 := by omega
  unfold requiredCells Small.FirstLists.required
  dsimp only
  simp only [size,short,need29 valid,book29_cap 0 (by decide)]
  split
  · rfl
  rw [eq,Nat.mul_comm _ 4]

#print axioms required29
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
