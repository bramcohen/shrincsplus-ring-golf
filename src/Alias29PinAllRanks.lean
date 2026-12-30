import Alias29PinSite
import Alias29PinWeight
import Alias29WaveGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
abbrev Rank8 (i : Fin 11) := Fin (radix i.val)
def swap8 (i : Fin 11) : Rank8 i × Vector11 ≃ Rank8 i × Vector11 where
  toFun a := (a.2 i,Function.update a.2 i a.1)
  invFun a := (a.2 i,Function.update a.2 i a.1)
  left_inv a := by simp
  right_inv a := by simp
theorem refresh8 (i : Fin 11) (f : Vector11 → ℚ) :
    avg f = avg (fun z : Rank8 i => avg (fun x => f (Function.update x i z))) := by
  let : Nonempty (Rank8 i) := ⟨⟨0,(Paths.limits i.val).1⟩⟩
  have e := avgCongr (swap8 i) (fun x => f x.2)
  rw [avgProd,avgProd] at e
  change avg (fun _ : Rank8 i => avg f) = _ at e
  rw [avgConst] at e
  exact e
theorem reduceRank8 (f : Rank8 9 → Rank8 10 → ℚ) :
    avg (fun x : Vector11 => f (x 9) (x 10)) = avg (fun a => avg (f a)) := by
  let : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  rw [refresh8 9]
  apply congrArg avg
  funext a
  rw [refresh8 10]
  simp [Function.update_of_ne (show (10 : Fin 11) ≠ 9 by decide),avgConst]
#print axioms reduceRank8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
