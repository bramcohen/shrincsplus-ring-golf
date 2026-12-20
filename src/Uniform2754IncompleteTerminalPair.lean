import Uniform2754IncompleteTerminalCompare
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
open _root_.Uniform2754.IncompleteLaw (spec32)
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev MaskRow (H : Type) := H → Fin 16
abbrev EndRow (H : Type) := Option H → Digit
abbrev lastCode := _root_.Alias29.Alphabet.last

def asMasks (v : Option H → WordRank) : MaskRow H :=
  fun i => compareAt (unpack lastCode (v none).val) lastCode (v (some i)).val

def maskMean (F : MaskRow H → ℚ) : ℚ :=
  ∑ j ∈ range spec32.count, (spec32.fee j : ℚ) *
    ∑ m : MaskRow H, (∏ i, (spec32.comp j (m i).val : ℚ)) * F m

def targetRow (H : Type) : (Option H → WordRank) ≃ WordRank × (H → WordRank) where
  toFun v := (v none,fun i => v (some i))
  invFun p i := Option.elim i p.1 p.2
  left_inv v := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem maskMeanEq (ok : Matches spec32 lastCode) (F : MaskRow H → ℚ) :
    avg (fun v => F (asMasks v)) = maskMean F := by
  rw [avgCongr (targetRow H),avgProd]
  exact ok.column F

def compare9 (s : Finset (Fin n)) (d : DrawRanks n) := asMasks (word9 ∘ project s d)
def compare10 (s : Finset (Fin n)) (d : DrawRanks n) := asMasks (word10 ∘ project s d)
def guardColumn (s : Finset (Fin n)) (d : DrawRanks n) := GuardTile.digit ∘ project s d

theorem pairLaw (ok : Matches spec32 lastCode) (s : Finset (Fin n))
    (F : MaskRow s → MaskRow s → EndRow s → ℚ) :
    avg (fun d => F (compare9 s d) (compare10 s d) (guardColumn s d)) =
      maskMean (fun m => maskMean (fun l => avg (F m l))) := by
  unfold compare9 compare10 guardColumn
  rw [joint s (fun a b => F (asMasks a) (asMasks b))]
  simp_rw [←maskMeanEq ok]

#print axioms pairLaw
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
