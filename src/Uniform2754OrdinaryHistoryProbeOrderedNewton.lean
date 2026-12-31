import Uniform2754OrdinaryHistoryProbeOrderedInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

def linear (x y : ℚ) (a : ℚ × ℚ) := (a.1+a.2*x,a.2*y)
def transform (x y : ℚ) (f : ℕ → ℚ) (i : ℕ) :=
  mix (List.replicate i (x,y)) f 0

theorem transport (x y : ℚ) (f : ℕ → ℚ) (L : Rolling.Rates) :
    mix L (transform x y f) 0 = mix (L.map (linear x y)) f 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    have step : mix [a] (transform x y f) = transform x y (mix [linear x y a] f) := by
      funext j
      unfold transform
      rw [slide]
      simp only [mix,linear,List.replicate_succ]
      ring
    rw [List.map_cons,←lastFirst,←lastFirst (linear x y a),←nest,←nest,step,ih]

def inverse (shift : ℚ) (F : ℕ → ℚ) := transform (shift-256) 256 F

theorem rebase (e : ℚ) (f : ℕ → ℚ) :
    inverse e (atRate radius f) = transform (e-2048) 2048 f := by
  funext i
  change mix (List.replicate i (e-256,256)) (transform (1-2048*radius) (2048*radius) f) 0 = _
  rw [transport,List.map_replicate]
  have t : linear (1-2048*radius) (2048*radius) (e-256,256) = (e-2048,2048) := by
    unfold linear radius
    ext <;> ring
  rw [t]
  rfl

theorem shifted (f : ℕ → ℚ) :
    inverse 12 (atRate radius f) = Seam.diff f := by
  rw [rebase,show (12:ℚ)-2048= -2036 by norm_num]
  rfl

def feePad (e : ℚ) (a : ℚ × ℚ) := (a.1+(12-e)*a.2,a.2)

theorem restore (e : ℚ) (L : Rolling.Rates) (f : ℕ → ℚ) :
    mix L (Seam.diff f) 0 =
      mix (L.map (feePad e)) (inverse e (atRate radius f)) 0 := by
  change mix L (transform (-2036) 2048 f) 0 = _
  rw [rebase,transport,transport,List.map_map]
  have t : linear (e-2048) 2048 ∘ feePad e = linear (-2036) 2048 := by
    funext a
    simp only [Function.comp_apply,feePad,linear]
    congr 1
    ring
  rw [t]

#print axioms shifted
#print axioms restore
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
