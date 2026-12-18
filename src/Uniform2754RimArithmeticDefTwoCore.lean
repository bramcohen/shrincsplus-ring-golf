import Uniform2754RimArithmeticDefFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- Unpadded raw moments used by the two-helper calculation. -/
structure RankTwo where
  y : ℕ
  xy : ℕ
  yy : ℕ
  aybx : ℕ
  byy : ℕ
  b : ℕ
  deriving DecidableEq

def rawRankTwo (p : Pattern) : RankTwo :=
  let L := fastRanks p
  ⟨(L.map fun (_,_,_,v,w) => w*v).sum,
   (L.map fun (_,_,u,v,w) => w*(u*v)).sum,
   (L.map fun (_,_,_,v,w) => w*(v*v)).sum,
   (L.map fun (r,s,u,v,w) => w*(r*v+s*u)).sum,
   (L.map fun (_,s,_,v,w) => w*(s*v)).sum,
   (L.map fun (_,s,_,_,w) => w*s).sum⟩

/-- The stored key is checked at every use. An incomplete cache or a
collision only affects speed. -/
structure CheckedTwo where
  pattern : Pattern
  value : RankTwo
  checked : value = rawRankTwo pattern

def rankTwoKey (p : Pattern) : ℕ :=
  p.foldl (fun n s => 8*n + 4*s.1.toNat + 2*s.2.1.toNat + s.2.2.toNat) 0

def rankTwoRead (cache : ℕ → CheckedTwo) (p : Pattern) : RankTwo :=
  let z := cache (rankTwoKey p)
  if z.pattern = p then z.value else rawRankTwo p

theorem rankTwoRead_eq (cache : ℕ → CheckedTwo) (p : Pattern) :
    rankTwoRead cache p = rawRankTwo p := by
  simp only [rankTwoRead]
  split
  · rename_i e
    exact (cache (rankTwoKey p)).checked.trans (congrArg rawRankTwo e)
  · rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
