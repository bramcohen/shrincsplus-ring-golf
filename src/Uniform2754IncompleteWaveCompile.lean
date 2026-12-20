import Uniform2754IncompleteWaveScheme
import Uniform2754IncompleteWaveMarks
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
open _root_.Uniform2754.IncompleteSlots (Weight sadd szero smul)

def spread (i : ℕ) (inner : Bool) (v : ℕ) : List Weight → ℕ → Scheme
  | [], _ => .fail
  | w::ws, d => .add (.scale (portion w v) (.test (.band i inner d w 1)))
      (spread i inner v ws (d+1))

theorem spreadPrice (i : ℕ) (inner : Bool) (v : ℕ) (ws : List Weight) (d : ℕ) :
    (spread i inner v ws d).price = fraction ws v := by
  induction ws generalizing d with
  | nil => funext j l e; simp [spread,Scheme.price,fraction,szero]
  | cons w ws ih =>
    rw [spread,Scheme.price,ih]
    funext j l e
    simp [sadd,Scheme.price,Test.price,fraction]

def choices (u : ℕ → Scheme) : ℕ → Scheme
  | 0 => .fail
  | m+1 => .add (choices u m) (u m)

theorem choicesPrice (u : ℕ → Scheme) (a j l e : ℕ) :
    (choices u a).price j l e = ∑ m ∈ range a, (u m).price j l e := by
  induction a with
  | zero => simp [choices,Scheme.price,szero]
  | succ a ih => rw [choices,Scheme.price,sadd,ih,sum_range_succ]

def Plan.compile (i : ℕ) (inner : Bool) : Plan → ℕ → Scheme
  | .grant, _ => .grant
  | .fail, _ => .fail
  | .fractional ws v, d => spread i inner v ws d
  | .full w top next, d =>
    choices (fun m => .join (.test (.band i inner d w m))
      (fun _ => (next m).compile i inner (d+1))) (top+1)

theorem Plan.compilePrice (i : ℕ) (inner : Bool) (u : Plan) (d : ℕ) :
    (u.compile i inner d).price = u.price := by
  induction u generalizing d with
  | grant => rfl
  | fail => rfl
  | fractional ws v => exact spreadPrice i inner v ws d
  | full w top next ih =>
    funext j l e
    rw [compile,choicesPrice,price]
    refine sum_congr rfl fun m _ => ?_
    simp only [Scheme.price,Test.price,ih]
    rfl

#print axioms Plan.compilePrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
