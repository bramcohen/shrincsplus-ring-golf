import Alias29EntrySize
import Alias29UniformSmall
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
def safeAt (q u d : ℕ) := Integer.shapeSafe q (11-d) (Integer.phase u q d) ∧
    Integer.singleSafe q (Integer.uniform u q d)
structure SizeBundle (q : ℕ) : Prop where
  s1 : safeAt q 16 1
  s2 : safeAt q 16 2
  s3 : safeAt q 16 3
  s4 : safeAt q 16 4
  s5 : safeAt q 16 5
  s6 : safeAt q 16 6
  s7 : safeAt q 16 7
  s8 : safeAt q 16 8
  s9 : safeAt q 16 9
  a : safeAt q 16 10
  b : safeAt q 32 10
  c : safeAt q 64 10
theorem bundleOf {q : ℕ}
    (h : safeAt q 16 1 ∧ safeAt q 16 2 ∧ safeAt q 16 3 ∧ safeAt q 16 4 ∧
         safeAt q 16 5 ∧ safeAt q 16 6 ∧ safeAt q 16 7 ∧ safeAt q 16 8 ∧
         safeAt q 16 9 ∧ safeAt q 16 10 ∧ safeAt q 32 10 ∧ safeAt q 64 10) :
    SizeBundle q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
theorem bundleVerified {q u : ℕ} (h : SizeBundle q) (hu : Width u) : VerifiedSize u q := by
  intro j hl hh
  by_cases e : j=1
  · subst j
    rcases hu with rfl|rfl|rfl
    · exact h.a
    · exact h.b
    · exact h.c
  rw [phaseSame u 16 _ _ (by omega),uniformSame u 16 _ _ (by omega)]
  have hj : 2≤j := by omega
  interval_cases j
  · exact h.s9
  · exact h.s8
  · exact h.s7
  · exact h.s6
  · exact h.s5
  · exact h.s4
  · exact h.s3
  · exact h.s2
  · exact h.s1
theorem smallAt {q u d : ℕ} (hq : q≤6) (hu : Width u) (hd : d≤10)
    (h : Integer.shapeSafe q (11-d) (Integer.phase u q d)) : safeAt q u d := by
  refine ⟨h,?_⟩
  have e := Integer.shortAll q hq
  rcases hu with rfl|rfl|rfl
  · exact e.1 d hd
  · exact e.2.1 d hd
  · exact e.2.2 d hd
#print axioms bundleVerified
end Short2755.Primary.RootGame.Alias29.Reentry
