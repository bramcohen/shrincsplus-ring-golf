import Uniform2754HighSourceOrbitPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

abbrev Bands := Fin 3 → Fin 4

def countBand (B : Bands) (j : Fin 4) : ℕ :=
  (if B 0=j then 1 else 0)+(if B 1=j then 1 else 0)+(if B 2=j then 1 else 0)

def layout (B : Bands) : Weights := (countBand B 0,countBand B 1,countBand B 2)
def sortedBy (B : Bands) (g : Fin 6) := ∀ i : Fin 3, (B (order g i)).val = band (layout B) i

theorem arrangeThree : ∀ a b c : Fin 4,
    layout ![a,b,c] ∈ Joint.terms ∧ ∃ g : Fin 6,∀ i : Fin 3,
      (![a,b,c] (order g i)).val=band (layout ![a,b,c]) i := by
  decide +kernel

theorem arrange (B : Bands) : layout B ∈ Joint.terms ∧ ∃ g,sortedBy B g := by
  have h : ![B 0,B 1,B 2]=B := by funext i;fin_cases i <;> rfl
  simpa only [h,sortedBy] using arrangeThree (B 0) (B 1) (B 2)

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} (P : Prefix s f k t)
def scheduled (lag : ℕ) (b : Fin 4) : Stop → Prop
  | none => b.val=3
  | some (d,r) => b.val < 3 ∧ lag+4*(b.val+1) ≤ d ∧ Role P d r

theorem calendar {e : Weights} {i : Fin 3} {b : Fin 4} {x : Stop}
    (m : b.val=band e i) (ok : scheduled P lag b x) :
    suitable P lag e.1 e.2.1 e.2.2 i.val x := by
  unfold band at m
  cases x with
  | none => rw [scheduled] at ok;rw [suitable];split_ifs at m <;> omega
  | some y =>
    obtain ⟨d,r⟩ := y
    rw [scheduled] at ok
    obtain ⟨ht,hd,role⟩ := ok
    rw [suitable]
    refine ⟨?_,?_,role⟩
    · split_ifs at m <;> omega
    split_ifs at m ⊢ <;> omega
#print axioms arrange
#print axioms calendar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
