import Uniform2754RimArithmeticScaleReducedSwap
import Uniform2754RimArithmeticEndReducedPages00
import Uniform2754RimArithmeticEndReducedPages01
import Uniform2754RimArithmeticEndReducedPages02
import Uniform2754RimArithmeticEndReducedPages11
import Uniform2754RimArithmeticEndReducedPages12
import Uniform2754RimArithmeticEndReducedPages22

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardReduce
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private def reducedPhysical : Moments := fun v c h =>
  if c+h ≤ 34 then
    if v = (0,0) then GuardReduce.lookup cert00.pages c h else
    if v = (0,1) then GuardReduce.lookup cert01.pages c h else
    if v = (0,2) then GuardReduce.lookup cert02.pages c h else
    if v = (1,0) then GuardReduce.lookup cert01.pages c h else
    if v = (1,1) then GuardReduce.lookup cert11.pages c h else
    if v = (1,2) then GuardReduce.lookup cert12.pages c h else
    if v = (2,0) then GuardReduce.lookup cert02.pages c h else
    if v = (2,1) then GuardReduce.lookup cert12.pages c h else
    if v = (2,2) then GuardReduce.lookup cert22.pages c h else
    guards v c h
  else guards v c h

private theorem reducedPhysical_eq : reducedPhysical = guards := by
  funext v c h
  unfold reducedPhysical
  split
  · next hd =>
    split
    · next he => rw [he]; exact lookup_eq cert00 sorted00 c h hd
    split
    · next he => rw [he]; exact lookup_eq cert01 sorted01 c h hd
    split
    · next he => rw [he]; exact lookup_eq cert02 sorted02 c h hd
    split
    · next he => rw [he]; exact (lookup_eq cert01 sorted01 c h hd).trans (guards_swap (1,0) c h)
    split
    · next he => rw [he]; exact lookup_eq cert11 sorted11 c h hd
    split
    · next he => rw [he]; exact lookup_eq cert12 sorted12 c h hd
    split
    · next he => rw [he]; exact (lookup_eq cert02 sorted02 c h hd).trans (guards_swap (2,0) c h)
    split
    · next he => rw [he]; exact (lookup_eq cert12 sorted12 c h hd).trans (guards_swap (2,1) c h)
    split
    · next he => rw [he]; exact lookup_eq cert22 sorted22 c h hd
    rfl
  · rfl

/-- Depths above two block exactly the same positions as depth two. -/
theorem guards_cap (v : Cut) (c h : ℕ) :
    guards (min v.1 2,min v.2 2) c h = guards v c h := by
  have e : positions (min v.1 2,min v.2 2) = positions v := by
    funext u
    have hz (k : ℕ) : min k 2 = 0 ↔ k = 0 := by omega
    have ht (k : ℕ) : min k 2 < 2 ↔ k < 2 := by omega
    simp only [positions,hz,ht]
  simp only [guards_eq_sieve,sieve,e]

def reducedGuard : Moments := fun v c h =>
  reducedPhysical (min v.1 2,min v.2 2) c h

theorem reducedGuard_eq : reducedGuard = guards := by
  funext v c h
  rw [reducedGuard,reducedPhysical_eq,guards_cap]

def reducedThirtyFour : Cache := ⟨reducedGuard,reducedGuard_eq⟩

#print axioms reducedGuard_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
