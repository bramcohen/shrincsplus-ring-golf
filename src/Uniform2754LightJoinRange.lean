import Uniform2754LightStage2Join
import Uniform2754LightTripleChecks32
import Uniform2754LightTripleChecks64
import Uniform2754LightTripleChecks2132
import Uniform2754LightTripleChecks2164
import Uniform2754LightTripleChecks2232
import Uniform2754LightTripleChecks2264
import Uniform2754LightTripleChecks2332
import Uniform2754LightTripleChecks2364

/-! UNTESTED. The range statement for loads twenty to twenty-three and tests zero to two at every width. `triple16` is the width
sixteen case; `triple32` and `triple64` are the width thirty-two and sixty-four cases with the public cut pair tables `pair32t` and
`pair64t`, one case per load, each from the corresponding `tripleChecks` module. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def pair32t : Nat → Nat × Nat
  | 20 => firstPair32
  | 21 => firstPair21W32
  | 22 => firstPair22W32
  | 23 => firstPair23W32
  | _ => (0, 0)

def pair64t : Nat → Nat × Nat
  | 20 => firstPair64
  | 21 => firstPair21W64
  | 22 => firstPair22W64
  | 23 => firstPair23W64
  | _ => (0, 0)

theorem triple32 (t : Nat) (h20 : 20 ≤ t) (h23 : t ≤ 23) {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨32,t,(pair32t t).1,(pair32t t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact tripleChecks32 a b n hn
  · exact tripleChecks21W32 a b n hn
  · exact tripleChecks22W32 a b n hn
  · exact tripleChecks23W32 a b n hn

theorem triple64 (t : Nat) (h20 : 20 ≤ t) (h23 : t ≤ 23) {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨64,t,(pair64t t).1,(pair64t t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact tripleChecks64 a b n hn
  · exact tripleChecks21W64 a b n hn
  · exact tripleChecks22W64 a b n hn
  · exact tripleChecks23W64 a b n hn

#print axioms triple32
#print axioms triple64
end WarmCore.Intake.Light.Stream
