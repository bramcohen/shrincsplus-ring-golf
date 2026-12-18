import RootLedger
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def lastOwner (i : Fin 31) (t : Choice) : Fin 512 :=
  ⟨RootPrice.ownerAt (16*2^layer i) t 14 % 512, Nat.mod_lt _ (by decide)⟩
def group (i : Fin 31) (H : Hist i) (j : Fin 512) :=
  umean Choice (fun t => if lastOwner i t = j then RootPrice.score (layer i) H t else 0)

theorem groupNN (i : Fin 31) (H : Hist i) (j : Fin 512) : 0 ≤ group i H j := by
  apply umean_nonneg
  intro t
  split
  · exact RootPrice.nn _ _ _
  · exact le_rfl

theorem partition (i : Fin 31) (H : Hist i) : ∑ j, group i H j = obs i H := by
  unfold group umean
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  rfl

-- Factor a uniform helper list into a prefix and a terminal tape.
-- This prices all passing targets, including those needing reconstruction.
structure Split (i : Fin 31) where
  B : Type
  A : Type
  [fb : Fintype B]
  [fa : Fintype A]
  unpack : Hist i ≃ B × A
attribute [instance] Split.fb Split.fa

variable {i : Fin 31}
def fundsAt (s : Split i) (b : s.B) (j : Fin 512) (a : s.A) :=
  group i (s.unpack.symm (b,a)) j

def ceiling (s : Split i) :=
  umean s.B (fun b => min (∑ j, mu (fundsAt s b) j) (bound univ (fundsAt s b)))

def JointOK (s : Split i) := ∀ b j k, j ≠ k →
    umean s.A (fun a => fundsAt s b j a * fundsAt s b k a) ≤
      mu (fundsAt s b) j * mu (fundsAt s b) k

theorem byOwner (s : Split i) (h : JointOK s) :
    umean (Hist i) (fun H => price (obs i H)) ≤ ceiling s := by
  have e : umean (Hist i) (fun H => price (obs i H)) =
      umean (s.B × s.A) (fun x => price (obs i (s.unpack.symm x))) := by
    unfold umean
    rw [s.unpack.symm.sum_comp (fun H => price (obs i H)),Fintype.card_congr s.unpack.symm]
  rw [e,umean_prod]
  apply umean_mono
  intro b
  have k := clipped univ (fundsAt s b) (fun j a => groupNN _ _ _) (h b)
  simpa only [RootBudget.cost,fundsAt,partition] using k

theorem cover (w : Row) (s : ∀ i, Split i) (h : ∀ i, JointOK (s i)) :
    total w price ≤ ∑ i, Cells.weight w i * ceiling (s i) := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (byOwner _ (h i)) (Cells.nonneg w i)
#print axioms cover
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger
