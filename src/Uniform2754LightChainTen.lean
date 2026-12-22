import Uniform2754LightScanAll
import Uniform2754LightAgeGuard

/-! UNTESTED. Ten layer scan over the closed chain. Stages three and later are tested by `tenGuard` over `chain s`
(`scanTen`); `scanTen_test` gives `s.test (n+3)` through `cubeGuard_of_ten`, `square_of_cube` and `squareGuard_next`. With
`scanChain s 2` for stages one and two and `rootClosed s`, `scan_ten_all` gives every `s.test n` for `n <= m+2`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def scanTen (s : Setup) (m : Nat) : Bool :=
  (List.range m).all fun n => tenGuard s (n+3) (chain s (n+2))

theorem scanTen_test (s : Setup) (m : Nat) (h : scanTen s m = true) (n : Nat) (hn : n < m) :
    s.test (n+3) = true := by
  have h1 := (List.all_eq_true.mp h) n (List.mem_range.mpr hn)
  rw [← state_succ_chain s (n+2)] at h1
  have h2 := cubeGuard_of_ten s (n+2) (by omega) h1
  exact squareGuard_next s (n+2) (square_of_cube s (n+3) (by omega) h2)

theorem scan_ten_all (s : Setup) (m : Nat) (h0 : rootClosed s = true) (h2 : scanChain s 2 = true)
    (h : scanTen s m = true) (n : Nat) (hn : n ≤ m + 2) : s.test n = true := by
  by_cases hs : n ≤ 2
  · exact scanChain_all s 2 h0 h2 n hs
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact scanTen_test s m h k (by omega)

#print axioms scanTen_test
#print axioms scan_ten_all
end WarmCore.Intake.Light.Stream
