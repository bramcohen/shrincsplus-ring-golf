import Owners
import GuardLink
import RootIndividual
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Sixteen
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget RootIndividual
open _root_.Short2755.Primary.Grid.Join.Measure
open Terminal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable (i : Fin 31) (b : Fin (load i) → Front) (a : Fin (load i) → Guard)
def tape : Hist i := fun n => attach (b n) (a n)

theorem hitCount (t : Choice) :
    (Rare.hits (Rare.endAt i) (Rare.endAt i t) (tape i b a)).card =
      Terminal.count i b (lastOwner i t) := by
  unfold Terminal.count Active
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext n
  rw [Rare.hits,mem_filter,mem_filter]
  simp only [mem_univ,true_and,tape,Rare.endAt,Fin.ext_iff]
  rw [lastVal i (b n) (a n)]
  unfold lastOwner
  simp [Nat.mod_eq_of_lt (lastLt _ t)]

def keep (j : Fin 512) (x : ℚ) := if 17 ≤ Terminal.count i b j then 0 else x
def f (j : Fin 512) (x : (split i).A) := keep i b j (fundsAt (split i) b j x)

theorem decompose :
    Rare.trimmed i 17 (tape i b a) = ∑ j, f i b j a := by
  have each (j : Fin 512) : f i b j a =
      umean Choice (fun t => if lastOwner i t = j then Rare.keep i 17 (tape i b a) t else 0) := by
    change keep i b j (group i (tape i b a) j) = _
    unfold keep
    split
    next h =>
      refine (umean_const Choice 0).symm.trans ?_
      apply umean_congr
      intro t
      by_cases e : lastOwner i t = j <;> simp [Rare.keep,hitCount,e,h]
    next h =>
      apply umean_congr
      intro t
      by_cases e : lastOwner i t = j <;> simp [Rare.keep,hitCount,e,h]
  simp_rw [each]
  rw [← umean_sum]
  apply umean_congr
  intro t
  simp

def weight (j : Fin 512) := keep i b j (preMass i b j)
def mom (j : Fin 512) (k : ℕ) :=
  if 17 ≤ Terminal.count i b j then 0 else
    (preMass i b j)^k * law (Terminal.count i b j) (fun r => r^k)

theorem rawMoment (j : Fin 512) (k : ℕ) (hk : k ≠ 0) :
    umean (split i).A (fun x => (f i b j x)^k) = mom i b j k := by
  unfold f keep mom
  split
  next _ => simp [hk,umean]
  next _ => simp only [ownerMoment,momentLaw]

theorem nonneg (j : Fin 512) (x : (split i).A) : 0 ≤ f i b j x := by
  unfold f keep
  split
  · exact le_rfl
  · exact groupNN _ _ _
#print axioms decompose
#print axioms rawMoment
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Sixteen
