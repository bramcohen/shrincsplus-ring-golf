import Uniform2754RimArithmeticDefCompress

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

def opened (p : List Bool) : Pattern := p.map (fun s => (s,true,true))

/-- With f fixed, make (x+yB)^f part of the weight before sorting by (a,b). -/
def weightedAB (f B : ℕ) (L : List RankAtom) : List CenterAtom :=
  L.map fun (r,s,u,v,w) => (r,s,w*(u+v*B)^f)

theorem weightedAB_eval (L : List RankAtom) (c f B : ℕ) :
    ((abCompact (weightedAB f B L)).map fun z => z.2.2 * (z.1 + z.2.1 * B)^c).sum =
      readRanks L c f B := by
  rw [abCompact_eq (weightedAB f B L) (fun u v => (u+v*B)^c)]
  unfold weightedAB readRanks
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨r,s,u,v,w⟩ := z
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem packedAB_eval (p : Pattern) (c f B : ℕ) :
    ((abCompact (weightedAB f B (fastRanks p))).map fun z =>
      z.2.2 * (z.1 + z.2.1 * B)^c).sum = packedRanks p c f B :=
  (weightedAB_eval (fastRanks p) c f B).trans (readRanks_eq p c f B)

#print axioms packedAB_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
