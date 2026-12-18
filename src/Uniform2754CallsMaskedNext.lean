import Uniform2754CallsCarried
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Stage)
open Hypertree (Path Instructions)
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 20480

def redact (k : Stage) (defaults y : Path) : Path :=
  (y.1,if k = .second ∨ k = .third then y.2.1 else defaults.2.1,
    if k = .third then y.2.2 else defaults.2.2)

theorem redact_prefix (k : Stage) (defaults y : Path) : samePrefix k y (redact k defaults y) :=
  ⟨rfl,fun h => by simp [redact,h],fun h => by simp [redact,h]⟩

theorem redact_equal (k : Stage) (defaults x y : Path) (p : samePrefix k x y) :
    redact k defaults x = redact k defaults y := by
  unfold redact
  refine Prod.ext p.1 (Prod.ext ?_ ?_)
  · dsimp only
    split
    · exact p.2.1 (by assumption)
    rfl
  · dsimp only
    split
    · exact p.2.2 (by assumption)
    rfl

variable {H : Type} {addr : Layout} (d : Instructions H addr) (a : Answer) (k : Stage)
def maskedNext (defaults : Path) : Instructions H addr :=
  {d with next := fun b t x r => d.next b t (redact r defaults x) r}

theorem masked_local (defaults : Path) : LocalNext (maskedNext d defaults) a k := by
  intro t x y p
  simp only [maskedNext,redact_equal k defaults x y p]

theorem masked_agrees (defaults : Path) (h : LocalNext d a k) (t : Wire.Table) (y : Path) :
    (maskedNext d defaults).next a t y k = d.next a t y k :=
  (h t y _ (redact_prefix k defaults y)).symm
#print axioms masked_local
#print axioms masked_agrees
end
end Uniform2754.Calls.Fixed
