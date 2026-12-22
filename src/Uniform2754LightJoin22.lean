import Uniform2754LightTripleChecks22
import Uniform2754LightTripleChecks2232
import Uniform2754LightTripleChecks2264

/-! UNTESTED. The uniform load twenty-two statement for tests zero to two across all three widths, as `Join21`. For each width
`w` in `16, 32, 64`, any setup with the public cut pair `firstPair22` (width sixteen), `firstPair22W32` or `firstPair22W64`
whose cubes agree with `first16`, `first32` or `first64` and `middle16` below layer ten passes every test `n <= 2`. The three
cases are `tripleChecks22`, `tripleChecks22W32` and `tripleChecks22W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem join22 :
    (∀ {A B : Cube}, (∀ l, l < 10 → first16 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨16,22,firstPair22.1,firstPair22.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first32 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨32,22,firstPair22W32.1,firstPair22W32.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first64 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨64,22,firstPair22W64.1,firstPair22W64.2,A,B⟩ n = true) :=
  ⟨fun a b n hn => tripleChecks22 a b n hn,
   fun a b n hn => tripleChecks22W32 a b n hn,
   fun a b n hn => tripleChecks22W64 a b n hn⟩

#print axioms join22
end WarmCore.Intake.Light.Stream
