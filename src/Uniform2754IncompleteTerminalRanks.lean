import Uniform2754IncompleteTerminalChoices
import Uniform2754IncompleteGuardRank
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open Paths
open GuardTile (Digit)
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev WordRank := Fin 2025

def spread (H : Type) : (H → Rank) ≃ Strip H × (H → Digit) where
  toFun v := (fun i j => (GuardTile.whole (v j)).1 i,fun j => (GuardTile.whole (v j)).2)
  invFun z j := GuardTile.whole.symm (fun i => z.1 i j,z.2 j)
  left_inv v := by funext j; simp
  right_inv z := by simp

theorem refresh (i : Fin 11) (F : Strip H → ℚ) :
    avg F = avg (fun z : H → Fin (radix i.val) => avg (fun y => F (Function.update y i z))) := by
  rw [stripSplit i F]
  unfold avg
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem twoColumns (F : (H → WordRank) → (H → WordRank) → ℚ) :
    avg (fun z : Strip H => F (z 9) (z 10)) = avg (fun a => avg (F a)) := by
  let _ : Nonempty (Strip H) := ⟨fun i _ => ⟨0,(Paths.limits i.val).1⟩⟩
  rw [refresh 9]
  apply congrArg avg
  funext a
  rw [refresh 10]
  simp only [Function.update_self,Function.update_of_ne (show (10 : Fin 11) ≠ 9 by decide),
    avgConst]
  rfl

def word9 (x : Rank) : WordRank := (GuardTile.whole x).1 9
def word10 (x : Rank) : WordRank := (GuardTile.whole x).1 10

theorem columns (F : (H → WordRank) → (H → WordRank) → (H → Digit) → ℚ) :
    avg (fun x : H → Rank => F (word9 ∘ x) (word10 ∘ x) (GuardTile.digit ∘ x)) =
      avg (fun a => avg (fun b => avg (F a b))) := by
  change avg (fun x => F ((spread H x).1 9) ((spread H x).1 10) (spread H x).2) = _
  rw [avgCongr (spread H),avgProd]
  simp only [Equiv.apply_symm_apply]
  exact twoColumns (fun a b => avg (F a b))

#print axioms columns
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
