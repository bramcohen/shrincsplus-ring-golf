import Uniform2754ChainPrefixProofIndexSeal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
noncomputable section
theorem joinParts {i d j e total : ℕ} {b : Block} {P : PartialPage}
    (l : rangeOK b P i d = true) (r : rangeOK b P j e = true)
    (a : j = i+d) (c : total = d+e) :
    rangeOK b P i total = true := by
  subst j total
  exact glue l r
#print axioms joinParts

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
