import Uniform2754HighSourcePolynomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
def terms : List (ℕ × ℕ × ℕ) :=
 (List.range 4).flatMap fun i =>
  (List.range (4-i)).flatMap fun j =>
   (List.range (4-i-j)).map fun l => (i,j,l)
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
