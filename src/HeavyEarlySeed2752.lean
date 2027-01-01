import HeavyEarlyResume2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

section
variable (k : Fin 3) (n cut : ℕ)

def seed := resume (rowFor k n 36) cut 0 (initial (rowFor k n 36),0) 24

theorem seed_eq {j : ℕ} (lo : 36 ≤ j) :
    seed k n cut = run (rowFor k n j) cut 24 := by
  refine (resume_eq (rowFor k n 36) cut 0 24 rfl (by decide)).trans ?_
  refine same_run cut rfl rfl (by decide) (by simp only [rowFor]; omega) ?_
  left
  refine ⟨by decide,?_⟩
  simp only [Row.start,Row.block,rowFor]
  split <;> omega

def second (j : ℕ) := if j < 38 then 36 else 38

def layer28 (j : ℕ) :=
  resume (rowFor k n (second j)) cut 24 (seed k n cut) 4

theorem layer28_eq {j : ℕ} (lo : 36 ≤ j) (hi : j < 44) :
    layer28 k n cut j = run (rowFor k n j) cut 28 := by
  have small : 36 ≤ second j := by unfold second; split <;> omega
  refine (resume_eq _ _ _ 4 (seed_eq k n cut small) (by decide)).trans ?_
  change run (rowFor k n (second j)) cut 28 = _
  refine same_run cut rfl rfl small lo ?_
  by_cases h : j < 38
  · right
    have choices : j = 36 ∨ j = 37 := by omega
    rcases choices with rfl|rfl <;> simp [rowFor,Row.start,Row.block,Row.grouped,second]
  left
  rw [second,if_neg h]
  refine ⟨by decide,?_⟩
  simp only [Row.start,Row.block,rowFor]
  split <;> omega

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
  refine (resume_eq _ _ _ (evenDate j - 36) (layer28_eq k n cut l (u.trans_lt hi)) (by decide)).trans ?_
  rw [len]
  refine same_run cut rfl rfl (by simp only [stop,rowFor]; omega)
    (by simp only [stop,rowFor]; omega) (Or.inr ?_)
  interval_cases j <;> simp [evenDate,rowFor,Row.start,Row.block,Row.grouped]

def result (j : ℕ) :=
  resume (rowFor k n j) cut (stop j) (sharedPair k n cut j) (j+1-stop j)

theorem result_eq {j : ℕ} (lo : 36 ≤ j) (hi : j < 44) :
    result k n cut j = run (rowFor k n j) cut (j+1) := by
  have le : stop j ≤ j+1 := by unfold stop evenDate; omega
  exact (resume_eq _ _ _ (j+1-stop j) (sharedPair_eq k n cut lo hi)
    (by unfold stop evenDate; omega)).trans
    (congrArg (run (rowFor k n j) cut) (Nat.add_sub_of_le le))



end
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
variable {n : ℕ}
variable {j : ℕ}
def paid (r : Row) (cut : ℕ) (z : Cell n) : ℚ :=
  CensusIndex.read (CensusIndex.index r (run r cut (r.last+1)).1) (jointKey z)

theorem paid_eq (r : Row) (cut : ℕ) (z : Cell n) :
    paid r cut z = retainedCell r (run r cut (r.last+1)).1 z := by
  rw [paid,CensusIndex.index,CensusIndex.fold_read]
  simp [CensusIndex.read,Std.TreeMap.getD_emptyc]

def loss (r : Row) (cut : ℕ) := (run r cut (r.last+1)).2

theorem run_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (cut : ℕ) :
    let r := rowFor k n j
    let Y := paid (n:=n) r cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤ 2 * loss r cut := by
  apply envelope_loss (fun z : Cell n => mass k hn hj z.val) (paid (rowFor k n j) cut)
    (loss (rowFor k n j) cut)
  intro A
  simp only [paid_eq,loss]
  exact (set_initial k hn hj lo A).trans (run_dual _ cut A)



#print axioms paid_eq
#print axioms run_loss
#print axioms seed_eq
#print axioms layer28_eq
#print axioms sharedPair_eq
#print axioms result_eq
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
