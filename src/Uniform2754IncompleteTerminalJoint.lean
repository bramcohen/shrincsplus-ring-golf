import Uniform2754IncompleteTerminalRanks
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
open GuardTile (Digit)

def withTarget (H : Type) : (Rank × (H → Rank)) ≃ (Option H → Rank) where
  toFun x i := Option.elim i x.1 x.2
  invFun z := (z none,fun i => z (some i))
  left_inv _ := rfl
  right_inv z := by funext i; cases i <;> rfl

def project (s : Finset (Fin n)) (x : DrawRanks n) : Option s → Rank :=
  withTarget s (x.1,fun i => x.2 i.val)

theorem selectedRanks (s : Finset (Fin n)) (F : (Option s → Rank) → ℚ) :
    avg (fun x => F (project s x)) = avg F := by
  rw [avgCongr (withTarget s).symm F,avgProd,avgProd]
  apply congrArg avg
  funext r
  exact GuardTile.restrictRows s (fun v => F (withTarget s (r,v)))

theorem joint (s : Finset (Fin n))
    (F : (Option s → WordRank) → (Option s → WordRank) → (Option s → Digit) → ℚ) :
    avg (fun x => F (word9 ∘ project s x) (word10 ∘ project s x)
      (GuardTile.digit ∘ project s x)) = avg (fun a => avg (fun b => avg (F a b))) :=
  (selectedRanks s (fun v => F (word9 ∘ v) (word10 ∘ v) (GuardTile.digit ∘ v))).trans
    (columns F)

#print axioms joint
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
