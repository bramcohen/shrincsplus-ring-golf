import Uniform2754LightTripleChecks23
import Uniform2754LightTripleChecks2332
import Uniform2754LightTripleChecks2364

/-! UNTESTED. The uniform load twenty-three statement for tests zero to two across all three widths, as `Join22`. For each width
`w` in `16, 32, 64`, any setup with the public cut pair `firstPair23` (width sixteen), `firstPair23W32` or `firstPair23W64`
whose cubes agree with `first16`, `first32` or `first64` and `middle16` below layer ten passes every test `n <= 2`. The three
cases are `tripleChecks23`, `tripleChecks23W32` and `tripleChecks23W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem join23 :
    (∀ {A B : Cube}, (∀ l, l < 10 → first16 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨16,23,firstPair23.1,firstPair23.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first32 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨32,23,firstPair23W32.1,firstPair23W32.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first64 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨64,23,firstPair23W64.1,firstPair23W64.2,A,B⟩ n = true) :=
  ⟨fun a b n hn => tripleChecks23 a b n hn,
   fun a b n hn => tripleChecks23W32 a b n hn,
   fun a b n hn => tripleChecks23W64 a b n hn⟩

#print axioms join23
end WarmCore.Intake.Light.Stream
