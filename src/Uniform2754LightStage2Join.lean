import Uniform2754LightRange16
import Uniform2754LightTripleChecks20
import Uniform2754LightTripleChecks21
import Uniform2754LightTripleChecks22
import Uniform2754LightTripleChecks23

/-! UNTESTED. One range theorem for width sixteen through stage two: for every load `20 <= t <= 23`, any setup with the public cut
pair `pair16 t` whose cubes agree with `first16` and `middle16` below layer ten passes tests zero, one and two. The four cases are
`tripleChecks20` to `tripleChecks23`, as `range16` joins the root and first successor checks. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem triple16 (t : Nat) (h20 : 20 ≤ t) (h23 : t ≤ 23) {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨16,t,(pair16 t).1,(pair16 t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact tripleChecks20 a b n hn
  · exact tripleChecks21 a b n hn
  · exact tripleChecks22 a b n hn
  · exact tripleChecks23 a b n hn

#print axioms triple16
end WarmCore.Intake.Light.Stream
