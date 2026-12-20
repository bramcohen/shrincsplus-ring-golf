import Uniform2754IncompleteWaveColumns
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
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev midCode := _root_.Alias29.Alphabet.middle

def midMasks (v : Option H → MidRank) : MaskRow H :=
  fun i => compareAt (unpack midCode (v none).val) midCode (v (some i)).val

def midMean (F : MaskRow H → ℚ) : ℚ :=
  ∑ j ∈ range spec28.count, (spec28.fee j : ℚ) *
    ∑ m : MaskRow H, (∏ i, (spec28.comp j (m i).val : ℚ)) * F m

def midRow (H : Type) : (Option H → MidRank) ≃ MidRank × (H → MidRank) where
  toFun v := (v none,fun i => v (some i))
  invFun p i := Option.elim i p.1 p.2
  left_inv v := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem midMeanEq (ok : Matches spec28 midCode) (F : MaskRow H → ℚ) :
    avg (fun v => F (midMasks v)) = midMean F := by
  rw [avgCongr (midRow H),avgProd]
  exact ok.column F

def compare7 (s : Finset (Fin n)) (d : DrawRanks n) := midMasks (word7 ∘ Terminal.project s d)
def compare8 (s : Finset (Fin n)) (d : DrawRanks n) := asMasks (word8 ∘ Terminal.project s d)

theorem fourLaw (mid : Matches spec28 midCode) (last : Matches spec32 lastCode)
    (s : Finset (Fin n)) (F : MaskRow s → MaskRow s → MaskRow s → MaskRow s → EndRow s → ℚ) :
    avg (fun d => F (compare7 s d) (compare8 s d) (compare9 s d) (compare10 s d)
      (guardColumn s d)) =
      midMean (fun a => maskMean (fun b => maskMean (fun c => maskMean (fun d =>
        avg (F a b c d))))) := by
  let G := fun a b c d => F (midMasks a) (asMasks b) (asMasks c) (asMasks d)
  refine (selectedRanks s (fun v => G (word7 ∘ v) (word8 ∘ v) (word9 ∘ v) (word10 ∘ v)
    (GuardTile.digit ∘ v))).trans ((columns G).trans ?_)
  rw [←midMeanEq mid]
  apply congrArg avg
  funext a
  rw [←maskMeanEq last]
  apply congrArg avg
  funext b
  rw [←maskMeanEq last]
  apply congrArg avg
  funext c
  rw [←maskMeanEq last]

#print axioms fourLaw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
