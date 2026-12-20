import Uniform2754IncompletePathCoordinate
import Uniform2754IncompletePathSend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
namespace PathBill
open Paths

def pairFee (i : ℕ) (b : Fin 11) : ℚ :=
  avg (fun x : Fin (Paths.radix b.val) => avg (fun y : Fin (Paths.radix b.val) =>
    Masks.ind (digitAt b.val x i ≤ digitAt b.val y i)))

theorem comparePrice {i : ℕ} (hi : i < 44) (j : Fin n) :
    probability (compareAt i j) = pairFee i ⟨i/4,by omega⟩ := by
  let b : Fin 11 := ⟨i/4,by omega⟩
  let f := fun x y : Fin (Paths.radix b.val) =>
    Masks.ind (digitAt b.val x i ≤ digitAt b.val y i)
  have inner (x : Fin (Paths.radix b.val)) :
      avg (fun a : Fin n → Rank => f x ((splitRanks (a j)).1 b)) = avg (f x) :=
    (coordinate (fun _ : Fin n => Rank) j (fun y => f x ((splitRanks y).1 b))).trans
      (oneRank b (f x))
  rw [probability,avgProd]
  simp only [compareAt,ordinaryAt _ i b rfl]
  change avg (fun u : Rank => avg (fun a : Fin n → Rank =>
    f ((splitRanks u).1 b) ((splitRanks (a j)).1 b))) = _
  simp_rw [inner]
  exact oneRank b (fun x => avg (f x))

#print axioms comparePrice
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
