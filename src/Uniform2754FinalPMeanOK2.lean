import RootGamePositions
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P

/-- Off-diagonal form of the square of a sum: the law average of
`(sum_j f_j)^2 - sum_j f_j^2` is the sum of the cross terms. -/
theorem offdiag {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (μ : Short2755.Primary.RateAudit.Law I) (f : J → I → ℚ) :
    μ.ev (fun i => (Short2755.Primary.RootGame.sumAt f i)^2 - ∑ j, (f j i)^2) =
      Short2755.Primary.RootGame.pairs μ f := by
  rw [Short2755.Primary.RootGame.sub, Short2755.Primary.RootGame.square,
    Short2755.Primary.RootGame.interchange (μ := μ) (v := fun j i => (f j i)^2)]
  unfold Short2755.Primary.RootGame.diagonal
  ring

end Short2755.Primary.RootGame.Alias29.External.Final2754P
