import Uniform2754IncompleteTerminalPair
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
namespace EarlyCut
open Terminal Paths
open GuardTile (Digit)
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev MidRank := Fin 1445

def word7 (x : Rank) : MidRank := (GuardTile.whole x).1 7
def word8 (x : Rank) : WordRank := (GuardTile.whole x).1 8

theorem fourColumns (F : (H → MidRank) → (H → WordRank) → (H → WordRank) →
    (H → WordRank) → ℚ) :
    avg (fun z : Strip H => F (z 7) (z 8) (z 9) (z 10)) =
      avg (fun a => avg (fun b => avg (fun c => avg (F a b c)))) := by
  rw [Terminal.refresh 7]
  apply congrArg avg
  funext a
  rw [Terminal.refresh 8]
  apply congrArg avg
  funext b
  simp only [Function.update_self,Function.update_of_ne (show (8 : Fin 11) ≠ 7 by decide),
    Function.update_of_ne (show (9 : Fin 11) ≠ 7 by decide),
    Function.update_of_ne (show (10 : Fin 11) ≠ 7 by decide),
    Function.update_of_ne (show (9 : Fin 11) ≠ 8 by decide),
    Function.update_of_ne (show (10 : Fin 11) ≠ 8 by decide)]
  exact twoColumns (F a b)

theorem columns (F : (H → MidRank) → (H → WordRank) → (H → WordRank) →
    (H → WordRank) → (H → Digit) → ℚ) :
    avg (fun x : H → Rank => F (word7 ∘ x) (word8 ∘ x) (word9 ∘ x) (word10 ∘ x)
      (GuardTile.digit ∘ x)) =
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (F a b c d))))) := by
  change avg (fun x => F ((spread H x).1 7) ((spread H x).1 8) ((spread H x).1 9)
    ((spread H x).1 10) (spread H x).2) = _
  rw [avgCongr (spread H),avgProd]
  simp only [Equiv.apply_symm_apply]
  exact fourColumns (fun a b c d => avg (F a b c d))

#print axioms columns
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
