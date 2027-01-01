import Uniform2754HighSourceOrbitFirstWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def longEvent (j : ℕ) : Occurrence := fun k n a r =>
  ∃ x : Site, Many.roots ⟨x,(firstFrame k r j).reverse⟩ (Event.tapes k a) (j+12) (46-(j+12)) 64

def longBranch (j : ℕ) : Occurrence := retain (partialAt j 11) (longEvent j)
def shortBranch (j : ℕ) : Occurrence := discard (partialAt j 11) (longEvent j)

theorem partitionGap (k : Fin 3) (n j : ℕ) :
    occurrenceCost (partialAt j 11) k n =
      occurrenceCost (shortBranch j) k n + occurrenceCost (longBranch j) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext y
  by_cases g : longEvent j k n b y <;> simp [Masks.ind,longBranch,shortBranch,discard,retain,g]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
