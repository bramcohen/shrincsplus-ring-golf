import Uniform2754IncompleteD1SlotSeed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000000

/-- Seed inputs depend on the width and load alone. -/
def seedLoads (u : ℕ) : List ℕ :=
  if u = 16 then [13,14,15,16,17,18,19,20,21,22,23,24,25,26,28]
  else if u = 32 then [16,17,19,20,21,23,24,25,28]
  else if u = 64 then [28] else []

def seedCheck (u : ℕ) (qs : List ℕ) :=
  qs.all fun q => seedFits ⟨u,q,0⟩ 448

private theorem small16 : seedCheck 16 [13,14,15,16,17,18,19,20] = true := by decide +kernel
private theorem middle16 : seedCheck 16 [21,22,23,24] = true := by decide +kernel
private theorem high16 : seedCheck 16 [25,26,28] = true := by decide +kernel
private theorem small32 : seedCheck 32 [16,17,19,20,21] = true := by decide +kernel
private theorem high32 : seedCheck 32 [23,24,25,28] = true := by decide +kernel
private theorem high64 : seedCheck 64 [28] = true := by decide +kernel

theorem seedChecked (u : ℕ) : seedCheck u (seedLoads u) = true := by
  unfold seedLoads
  split
  next h =>
    subst u
    change seedCheck 16 ([13,14,15,16,17,18,19,20] ++ [21,22,23,24] ++ [25,26,28]) = true
    have cat (a b : List ℕ) : seedCheck 16 (a ++ b) = (seedCheck 16 a && seedCheck 16 b) :=
      List.all_append
    rw [cat,cat,small16,middle16,high16]
    rfl
  split
  next h =>
    subst u
    change seedCheck 32 ([16,17,19,20,21] ++ [23,24,25,28]) = true
    have cat (a b : List ℕ) : seedCheck 32 (a ++ b) = (seedCheck 32 a && seedCheck 32 b) :=
      List.all_append
    rw [cat,small32,high32]
    rfl
  split
  next h => subst u; exact high64
  rfl

theorem seedLoaded {r : Row} (mem : r.lanes ∈ seedLoads r.width) : seedFits r 448 = true :=
  List.all_eq_true.mp (seedChecked r.width) _ mem

#print axioms seedLoaded
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
