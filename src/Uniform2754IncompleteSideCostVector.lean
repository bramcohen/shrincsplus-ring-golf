import Uniform2754IncompleteSideCoefficient
import Uniform2754IncompleteSidePlaneRange

namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 2000000
variable {w n j x p work shift : Nat} {u v : Nat → Nat}

theorem costsEq (hp : 0 < p) (hi : p ≤ 12) (hs : 15 ≤ shift)
    (hw : work+10+shift ≤ w)
    (hu : ∀ d < n, u d < 32768) (hv : ∀ d < n, v d < 2^work) :
    let a := base j x p
    let s := 2^shift
    let f := upward (a.1*s) a.2
    let g := upward (1000*a.1*s) (a.2*2048*p)
    roundUp w n (work+10) shift (f*vec w n v + g*vec w n (fun d => v d * u d)) =
      vec w n (fun d => rounded j x p s (u d) (v d)) := by
  dsimp only
  rw [times,times,plus,roundUpEq (by omega) hw]
  · apply same
    intro d hd
    simp only [rounded,upward, Nat.add_sub_assoc (show 1 ≤ (2:Nat)^shift from Nat.pow_pos (by decide))]
  intro d hd
  exact costSize hp hi (hu d hd) hs (hv d hd)

#print axioms costsEq
end Uniform2754.SideEval.Wide
