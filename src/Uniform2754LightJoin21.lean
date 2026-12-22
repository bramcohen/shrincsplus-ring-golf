import Uniform2754LightTripleChecks21
import Uniform2754LightTripleChecks2132
import Uniform2754LightTripleChecks2164

/-! UNTESTED. The uniform load twenty-one statement for tests zero to two across all three widths. For each width `w` in
`16, 32, 64`, any setup with the public cut pair `firstPair21` (width sixteen), `firstPair21W32` or `firstPair21W64` whose cubes
agree with `first16`, `first32` or `first64` and `middle16` below layer ten passes every test `n <= 2`. The three cases are
`tripleChecks21`, `tripleChecks21W32` and `tripleChecks21W64`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem join21 :
    (∀ {A B : Cube}, (∀ l, l < 10 → first16 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨16,21,firstPair21.1,firstPair21.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first32 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨32,21,firstPair21W32.1,firstPair21W32.2,A,B⟩ n = true) ∧
    (∀ {A B : Cube}, (∀ l, l < 10 → first64 l = A l) → (∀ l, l < 10 → middle16 l = B l) →
      ∀ n, n ≤ 2 → Setup.test ⟨64,21,firstPair21W64.1,firstPair21W64.2,A,B⟩ n = true) :=
  ⟨fun a b n hn => tripleChecks21 a b n hn,
   fun a b n hn => tripleChecks21W32 a b n hn,
   fun a b n hn => tripleChecks21W64 a b n hn⟩

#print axioms join21
end WarmCore.Intake.Light.Stream
