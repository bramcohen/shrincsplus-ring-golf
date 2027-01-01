import Uniform2752LargeFirstReadRouteColumns
import Uniform2752LargeFirstNear

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

theorem first_age {xs : List Arc} {z : ℕ} (hz : z < 7) (tag : nearTag xs = z) :
    firstIndex xs = (Profile.early xs.toFinset).val ∧
      Profile.col xs.toFinset = 7 * firstIndex xs + z := by
  have eq : Profile.col xs.toFinset = 7 * (Profile.early xs.toFinset).val + z := by
    rw [← tag]
    rfl
  unfold firstIndex
  rw [eq]
  omega

theorem eligible_age {xs : List Arc} {k : Fin 3} {z j : ℕ} (hz : z < 7) (tag : nearTag xs = z)
    (start : ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val) : firstIndex xs ∈ eligible (6-k.val-j) := by
  rw [(first_age hz tag).1]
  refine mem_filter.mpr ⟨mem_range.mpr (Fin.isLt _),?_⟩
  let low : Fin 3 := ⟨min (6-k.val-j) 2,by omega⟩
  change low ≤ Profile.early xs.toFinset
  rw [Profile.early_iff]
  intro x hx
  have := start x (List.mem_toFinset.mp hx)
  dsimp only [low]
  omega

#print axioms eligible_age
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
