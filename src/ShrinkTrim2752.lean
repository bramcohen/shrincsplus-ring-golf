import Uniform2754RimArithmeticFusionChain
import Uniform2754RimArithmeticScaleAdaptivePrune

/-! Shrink2752.md, Trim blocks from original jobs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false
set_option maxHeartbeats 1800000

def pass (n w A : Nat) (T : Moments) (z : Job) (s : Nat) :=
  let P := shelf n w T
  allowed n w A P z && Adaptive.quiet s (columns A P z)

def single (n w A : Nat) (T : Moments) (z : Job) (s : Nat) : Values :=
  Adaptive.prune s n w (compressed w z.1) (columns A (shelf n w T) z)

variable {n w A : Nat} {T : Moments} {D : Need} {z y : Job} {s t : Nat}

theorem single_eq (h : pass n w A T z s = true) (c f : Nat) :
    single n w A T z s c f = value n w A (shelf n w T) c f z := by
  simp only [pass, Bool.and_eq_true] at h
  rw [single, Adaptive.prune_eq _ _ _ _ h.2, compressed_eq, value]

theorem pair (a : pass n w A T z s = true) (b : pass n w A T y t = true) :
    Chain n w A T D [z,y]
      (fun c h => single n w A T z s c h + single n w A T y t c h) := by
  constructor
  · simp only [pass, Bool.and_eq_true] at a b
    simp only [List.all_cons, a.1, b.1, List.all_nil, Bool.and_self]
  · intro c h _ _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      single_eq a, single_eq b]

theorem append {R S : Adaptive.Support} {x y : Values}
    (a : Chain n w A T D R x) (b : Chain n w A T D S y) :
    Chain n w A T D (R ++ S) (fun c h => x c h + y c h) :=
  a.join b fun _ _ _ _ => rfl

theorem agree {R : Adaptive.Support} {x y : Values}
    (a : Chain n w A T D R x) (b : Chain n w A T D R y)
    (c h : Nat) (hc : c+h ≤ n) (hd : D c h) : x c h = y c h :=
  (a.result c h hc hd).symm.trans (b.result c h hc hd)

#print axioms single_eq
#print axioms pair
#print axioms append
#print axioms agree
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
