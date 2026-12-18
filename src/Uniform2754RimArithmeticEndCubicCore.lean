import Uniform2754RimArithmeticDefTwoCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1500000

structure CubicMoments where
  x : ℕ
  xxy : ℕ
  xyy : ℕ
  yyy : ℕ
  deriving DecidableEq

def rawCubic (p : Pattern) : CubicMoments :=
  let L := fastRanks p
  ⟨(L.map fun (_,_,u,_,w) => w*u).sum,
   (L.map fun (_,_,u,v,w) => w*(3*u^2*v)).sum,
   (L.map fun (_,_,u,v,w) => w*(3*u*v^2)).sum,
   (L.map fun (_,_,_,v,w) => w*v^3).sum⟩

structure CheckedCubic where
  pattern : Pattern
  value : CubicMoments
  checked : value = rawCubic pattern

def readCubic (cache : ℕ → CheckedCubic) (p : Pattern) : CubicMoments :=
  let z := cache (rankTwoKey p)
  if z.pattern = p then z.value else rawCubic p

private theorem readCubic_eq (cache : ℕ → CheckedCubic) (p : Pattern) :
    readCubic cache p = rawCubic p := by
  simp only [readCubic]
  split
  · rename_i e
    exact (cache (rankTwoKey p)).checked.trans (congrArg rawCubic e)
  · rfl

/-- Four cached coefficients. Their powers of 32400 are applied after lookup. -/
def useCubic (cache : ℕ → CheckedCubic) (p : Pattern) (f i : ℕ) : ℕ :=
  match f,i with
  | 1,0 => 32400^77 * (readCubic cache p).x
  | 3,1 => 32400^75 * (readCubic cache p).xxy
  | 3,2 => 32400^75 * (readCubic cache p).xyy
  | 3,3 => 32400^75 * (readCubic cache p).yyy
  | _,_ => kernel p 0 f i

private theorem c010 (p : Pattern) (t : Word) : coeff p t 0 1 0 = x 0 p t := by
  simp [coeff]

private theorem c031 (p : Pattern) (t : Word) :
    coeff p t 0 3 1 = 3*(x 0 p t)^2*y 0 p t := by
  simp [coeff, show List.range 2 = [0,1] from rfl, Nat.choose]

private theorem c032 (p : Pattern) (t : Word) :
    coeff p t 0 3 2 = 3*x 0 p t*(y 0 p t)^2 := by
  simp [coeff, show List.range 3 = [0,1,2] from rfl, Nat.choose]

private theorem c033 (p : Pattern) (t : Word) :
    coeff p t 0 3 3 = (y 0 p t)^3 := by
  simp [coeff, show List.range 4 = [0,1,2,3] from rfl, Nat.choose]

theorem useCubic_eq (cache : ℕ → CheckedCubic) (p : Pattern) (f i : ℕ) :
    useCubic cache p f i = kernel p 0 f i := by
  unfold useCubic
  split
  · simp only [readCubic_eq,rawCubic,fastRanks_eq,List.map_map,Function.comp_def,kernel,c010]
  · simp only [readCubic_eq,rawCubic,fastRanks_eq,List.map_map,Function.comp_def,kernel,c031]
  · simp only [readCubic_eq,rawCubic,fastRanks_eq,List.map_map,Function.comp_def,kernel,c032]
  · simp only [readCubic_eq,rawCubic,fastRanks_eq,List.map_map,Function.comp_def,kernel,c033]
  · rfl

#print axioms useCubic_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
