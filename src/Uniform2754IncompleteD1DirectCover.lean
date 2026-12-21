import Uniform2754IncompleteD1PhysicalMoves
import Uniform2754IncompleteD1MoveCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {V : Frame n j → Prop} {w : ℚ}
variable (price : Price) (r : Row) (s : State) (m : Marks) (next : ℕ) (a : Bool)
variable (near far : ℕ)

def releasePrice (discount visit off : Bool) : ℚ :=
  if visit || !off || discount then 1 else 2

def directShare (visit off : Bool) (f : State → ℚ) :=
  ((if off then far else near : ℕ) : ℚ) / unit / 2 *
    releasePrice (rebate r t s && !s.pending) visit off *
    actionValue price r t f s m (directMove s next a (directTest visit off))

theorem directSplit (f : State → ℚ) :
    let cost := directShare (t:=t) price r s m next a near far
    cost false false f + cost false true f + (cost true false f + cost true true f) =
      directCost price r t f s m next a near far := by
  dsimp only [directShare,directCost]
  cases e : rebate r t s && !s.pending <;> simp [releasePrice,directTest] <;> ring

theorem singleCover (D : Bool → Bool → Demand n j)
    (each : ∀ visit off, childCover t V (D visit off)
      (fun f => w * directShare (t:=t) price r s m next a near far visit off f)) :
    childCover t V (fun x y tr => ∃ visit off, D visit off x y tr)
      (fun f => w * directCost price r t f s m next a near far) := by
  have pair (visit : Bool) := (each visit false).add (each visit true)
  refine ((pair false).add (pair true)).weaken ?_ ?_
  · rintro x y tr ⟨visit,off,h⟩
    cases visit <;> cases off <;> simp [h]
  intro f _
  rw [←mul_add,←mul_add,←mul_add,directSplit]

#print axioms singleCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
