import Uniform2754ChainPrefixProofIndexSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
noncomputable section
theorem finishRange {u n N v j : ℕ} {A : ℕ → Deck} {C : Switches} {F : Cache} {P Q : PartialPage}
    {b : Block} {m : ℕ} (eq : b = F j)
    (price : Q = pad (Higher.advance u j n N (A j) C (raisePage P)) v)
    (len : m = b.fine.len + b.pool.len)
    (h : rangeOK b Q 0 m = true) : ticket u n N A C F P v j = true := by
  subst m b Q
  unfold ticket
  exact decide_eq_true (acceptRange h)
#print axioms finishRange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
