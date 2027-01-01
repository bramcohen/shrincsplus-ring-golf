import HeavySharedSeed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Shared

variable (k : Fin 3) (n cut : ℕ)

def evenDate (j : ℕ) := 2*(j/2)
def stop (j : ℕ) := evenDate j - 8

def sharedPair (j : ℕ) :=
  let d := evenDate j
  resume (rowFor k n d) cut 28 (layer28 k n cut d) (d-36)

theorem sharedPair_eq {j : ℕ} (lo : 36 ≤ j) (hi : j < 44) :
    sharedPair k n cut j = run (rowFor k n j) cut (stop j) := by
  have l : 36 ≤ evenDate j := by unfold evenDate; omega
  have u : evenDate j ≤ j := by unfold evenDate; omega
  have len : 28 + (evenDate j - 36) = stop j := by unfold stop; omega
  refine (resume_eq _ _ _ (evenDate j - 36) (layer28_eq k n cut l (u.trans_lt hi))).trans ?_
  rw [len]
  refine same_run cut rfl rfl (by simp only [stop,rowFor]; omega)
    (by simp only [stop,rowFor]; omega) (Or.inr ?_)
  interval_cases j <;> simp [evenDate,rowFor,Row.start,Row.block,Row.grouped]

def finish (j : ℕ) :=
  resume (rowFor k n j) cut (stop j) (sharedPair k n cut j) (j+1-stop j)

theorem finish_eq {j : ℕ} (lo : 36 ≤ j) (hi : j < 44) :
    finish k n cut j = run (rowFor k n j) cut (j+1) := by
  have le : stop j ≤ j+1 := by unfold stop evenDate; omega
  exact (resume_eq _ _ _ (j+1-stop j) (sharedPair_eq k n cut lo hi)).trans
    (congrArg (run (rowFor k n j) cut) (Nat.add_sub_of_le le))

#print axioms sharedPair_eq
#print axioms finish_eq
end ClosePool.Shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
