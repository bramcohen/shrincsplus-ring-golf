import Uniform2754LightStage2Join
import Uniform2754LightJoinRange
import Uniform2754LightTripleChecks24
import Uniform2754LightTripleChecks2432
import Uniform2754LightTripleChecks2464
import Uniform2754LightTripleChecks25
import Uniform2754LightTripleChecks2532
import Uniform2754LightTripleChecks2564
import Uniform2754LightTripleChecks26
import Uniform2754LightTripleChecks2632
import Uniform2754LightTripleChecks2664
import Uniform2754LightTripleChecks27
import Uniform2754LightTripleChecks2732
import Uniform2754LightTripleChecks2764
import Uniform2754LightTripleChecks28
import Uniform2754LightTripleChecks2832
import Uniform2754LightTripleChecks2864

/-! UNTESTED. The late range statement for loads twenty to twenty-eight and tests zero to two at every width. For loads twenty to
twenty-three the cases are `triple16`, `triple32` and `triple64` (`Stage2Join`, `JoinRange`); for loads twenty-four to twenty-eight
each case is the corresponding `tripleChecks` module. The public cut pair tables `pair16l`, `pair32l` and `pair64l` have one case per
load (the earlier loads fall through to `pair16`, `pair32t` and `pair64t`). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def pair16l : Nat → Nat × Nat
  | 24 => firstPair24
  | 25 => firstPair25
  | 26 => firstPair26
  | 27 => firstPair27
  | 28 => firstPair28
  | t => pair16 t

def pair32l : Nat → Nat × Nat
  | 24 => firstPair24W32
  | 25 => firstPair25W32
  | 26 => firstPair26W32
  | 27 => firstPair27W32
  | 28 => firstPair28W32
  | t => pair32t t

def pair64l : Nat → Nat × Nat
  | 24 => firstPair24W64
  | 25 => firstPair25W64
  | 26 => firstPair26W64
  | 27 => firstPair27W64
  | 28 => firstPair28W64
  | t => pair64t t

theorem triple16late (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨16,t,(pair16l t).1,(pair16l t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple16 20 (by omega) (by omega) a b n hn
  · exact triple16 21 (by omega) (by omega) a b n hn
  · exact triple16 22 (by omega) (by omega) a b n hn
  · exact triple16 23 (by omega) (by omega) a b n hn
  · exact tripleChecks24 a b n hn
  · exact tripleChecks25 a b n hn
  · exact tripleChecks26 a b n hn
  · exact tripleChecks27 a b n hn
  · exact tripleChecks28 a b n hn

theorem triple32late (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨32,t,(pair32l t).1,(pair32l t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple32 20 (by omega) (by omega) a b n hn
  · exact triple32 21 (by omega) (by omega) a b n hn
  · exact triple32 22 (by omega) (by omega) a b n hn
  · exact triple32 23 (by omega) (by omega) a b n hn
  · exact tripleChecks24W32 a b n hn
  · exact tripleChecks25W32 a b n hn
  · exact tripleChecks26W32 a b n hn
  · exact tripleChecks27W32 a b n hn
  · exact tripleChecks28W32 a b n hn

theorem triple64late (t : Nat) (h20 : 20 ≤ t) (h28 : t ≤ 28) {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l) (n : Nat) (hn : n ≤ 2) :
    (⟨64,t,(pair64l t).1,(pair64l t).2,A,B⟩ : Setup).test n = true := by
  have h : t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple64 20 (by omega) (by omega) a b n hn
  · exact triple64 21 (by omega) (by omega) a b n hn
  · exact triple64 22 (by omega) (by omega) a b n hn
  · exact triple64 23 (by omega) (by omega) a b n hn
  · exact tripleChecks24W64 a b n hn
  · exact tripleChecks25W64 a b n hn
  · exact tripleChecks26W64 a b n hn
  · exact tripleChecks27W64 a b n hn
  · exact tripleChecks28W64 a b n hn

#print axioms triple16late
#print axioms triple32late
#print axioms triple64late
end WarmCore.Intake.Light.Stream
