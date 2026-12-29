import Uniform2752ReaderCoordinates

/-! Apply the fixed-side comparison to the two actual lines of
quarter zeros. The preceding half maps are collected in J. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Coordinates
open Finset
open Uniform2754.Menu (Answer Label label mass)
open Short2755.Windows (floorQ)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

def line (b : Bool) (v y : Label) : Label × Label :=
  if b then (v,y) else (y,v)

variable {X K T A : Type} (c : (Bool × Fin 5) ↪ K)
    (proj : Sample X K → T) (H : Bool → Label → Label)

def pair (z : Sample X K) (i : Fin 25) :=
  (zero c H z i false, zero c H z i true)

theorem on_line (z : Sample X K) (i : Fin 25) (b : Bool) {v : Label}
    (fixed : zero c H z i (!b) = v) :
    pair c H z i = line b v (H b (label (z.2 (c (b,index i b))))) := by
  subst v
  cases b <;> rfl

variable [DecidableEq K] [Fintype X] [Fintype K] [DecidableEq T] [Fintype A] [DecidableEq A]

theorem quarter (h : Omitted c proj) (e : T) (d : Bool) {i j : Fin 5} (ne : i ≠ j) :
    Comparison (fibre proj e)
      (fun z => label (z.2 (c (d,i))) = label (z.2 (c (d,j)))) := by
  have diff : c (d,i) ≠ c (d,j) := fun eq => ne (congrArg Prod.snd (c.injective eq))
  exact .nonce _ ((stable_fibre c proj h e (d,i) (d,j)).pair diff) (fun _ _ => Iff.rfl)

def path (J : Label × Label → A) (b : Bool) (v : Label) (a : Label) := J (line b v (H b a))

theorem half (h : Omitted c proj) (e : T) {i j : Fin 25} (lt : i < j)
    (vw : Label × Label) (J : Label × Label → A) (F : A → Label)
    (cap : let b := chooseSide i j
      weight (imageMass mass (path H J b vw.1)) (imageMass mass (path H J b vw.2))
        (fun a => a.1 ≠ a.2 ∧ F a.1 = F a.2) ≤ floorQ) :
    Comparison (part c proj H e i j (chooseSide i j) vw) (fun z =>
      let x := J (pair c H z i)
      let y := J (pair c H z j)
      x ≠ y ∧ F x = F y) := by
  let b := chooseSide i j
  refine (stable_part c proj H h e i j b vw).comparison (distinct c lt) _
    (path H J b vw.1) (path H J b vw.2) F ?_ cap
  intro z hz
  have eq := (mem_filter.mp hz).2
  have left : zero c H z i (!b) = vw.1 := congrArg Prod.fst eq
  have right : zero c H z j (!b) = vw.2 := congrArg Prod.snd eq
  dsimp only
  rw [on_line c H z i b left, on_line c H z j b right]
  exact Iff.rfl

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Coordinates
