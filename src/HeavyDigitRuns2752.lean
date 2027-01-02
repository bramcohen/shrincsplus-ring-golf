import HeavyDigitTable2752
import HeavyLaneLinear2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

def runs (C R O : Mix) (n a c : ℕ) :=
  List.replicate c C ++ List.replicate (a-c) R ++ List.replicate (n-a) O

def powers (B w : ℕ) (C R O : Mix) (n a c : ℕ) :=
  Mix.factor B w C ^ c * Mix.factor B w R ^ (a-c) * Mix.factor B w O ^ (n-a)

theorem runs_power (B w : ℕ) (C R O : Mix) (n a c : ℕ) :
    Mix.product B w (runs C R O n a c) = powers B w C R O n a c := by
  simp [Mix.product,runs,powers,List.prod_replicate]

theorem group_digit {n a c B D u x : ℕ} {F : ℕ → ℕ → ℚ}
    (C R O : Mix) (hc : C.small) (hr : R.small) (ho : O.small)
    (ca : c ≤ a) (an : a ≤ n) (fit : u*4096^n < B) (pos : 0 < D)
    (bound : Bounded B x u) (rep : Represents B (n+2) D x F) (i : ℕ) (hi : i ≤ 1) :
    applyLanes id F (grouped C.lane R.lane O.lane n a c) i 0 =
      (digit B (powers B (n+2) C R O n a c * x) (index (n+2) i 0) : ℚ) /
        ((D:ℚ)*2048^n) := by
  have ok : ∀ m ∈ runs C R O n a c, m.small := by
    intro m hm
    simp only [runs,List.mem_append,List.mem_replicate] at hm
    rcases hm with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact hc
    · exact hr
    · exact ho
  have len : (runs C R O n a c).length = n := by
    simp only [runs,List.length_append,List.length_replicate]
    omega
  have h := fold_digit (by omega : 0 < B) bound rep _ ok (by rw [len]; exact fit)
    i 0 (by rw [len]; omega)
  rw [runs_power,len] at h
  apply (eq_div_iff (by positivity : (D:ℚ)*2048^n ≠ 0)).mpr
  rw [mul_comm, h]
  simp [runs,grouped]

#print axioms runs_power
#print axioms group_digit
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
