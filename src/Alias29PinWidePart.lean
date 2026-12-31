import Alias29PinWideChoose
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {a : H → Path} {s q z : ℕ} {d : Fin 4}
instance : Inhabited Ticket := ⟨⟨0,0,1,by decide⟩⟩
def Part (s q z : ℕ) (d : Fin 4) (n : ℕ) (V : Finset H) (t : H → Ticket) :=
 let J := depth s d n
 let k := invoice q z s d n
 k ≤ ∑ j ∈ V,(t j).credit J ∧
 ∀ j ∈ V,(t j).d=d ∧ (t j).j ≤ J ∧ (options 8 (t j).j (t j).n).Nonempty ∧
   (∑ i ∈ V,(t i).credit J) < k+(t j).credit J
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
