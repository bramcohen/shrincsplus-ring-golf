import Uniform2754OrderedStartDirected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option Elab.async false
set_option exponentiation.threshold 512

namespace Start.Pooled

def offset (x : ℕ) := x.log2 - 11
def index (x : ℕ) := (x - 1) / 2^(offset x)

theorem index_lt (x : ℕ) : index x < 4096 := by
  by_cases h : x = 0
  · simp [index,h]
  unfold index
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have bound : x < 2^(12+offset x) :=
    (Nat.log2_lt h).mp (by unfold offset; omega)
  rw [pow_add,show (2:ℕ)^12 = 4096 by decide] at bound
  omega

theorem roundUp (x : ℕ) : x ≤ (index x + 1) * 2^(offset x) := by
  have less : x - 1 < (index x + 1) * 2^(offset x) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self (index x))
  omega

variable {ι : Type} {I : Finset ι} {U V B : ℕ → ℕ}

def gather (I : Finset ι) (U V : ι → ℕ) (j : ℕ) :=
  ∑ i ∈ I.filter (fun i => index (U i) = j), 2^(offset (U i)) * V i

theorem gathered {u v : ι → ℕ}
    (h : ∀ j < 4096, gather I u v j ≤ B j) :
    Ledger I u v (fun i => index (u i)) (fun i => offset (u i)) B :=
  ⟨fun _ _ => index_lt _,fun _ _ => roundUp _,h⟩

#print axioms gathered
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
