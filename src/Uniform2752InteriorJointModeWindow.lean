import Uniform2752InteriorJointLedgerBuild

/-! Exact mode decoding for the canonical joint ledger's emitted local operations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
set_option autoImplicit false

theorem modeForceFree_plain (j b : ℕ) : modeForceFree j b 0 = (0, 0) := by
  simp [modeForceFree]

theorem modeForceFree_free (j b l : ℕ) (hl : l < 4)
    (hstart : j < 4 * b + l) (hend : 4 * b + l ≤ j + 6) :
    modeForceFree j b (4 * b + l - j) = (0, 2 ^ l) := by
  have hne : 4 * b + l - j ≠ 0 := by omega
  have hle : 4 * b + l - j ≤ 6 := by omega
  have hsum : j + (4 * b + l - j) = 4 * b + l := by omega
  have hdiv : (4 * b + l) / 4 = b := by omega
  have hmod : (4 * b + l) % 4 = l := by omega
  simp [modeForceFree, hne, hle, hsum, hdiv, hmod]

theorem modeForceFree_forced (j b l : ℕ) (hl : l < 4)
    (hstart : j < 4 * b + l) (hend : 4 * b + l ≤ j + 6) :
    modeForceFree j b (4 * b + l - j + 6) = (l + 1, 0) := by
  have hdpos : 0 < 4 * b + l - j := by omega
  have hne : 4 * b + l - j + 6 ≠ 0 := by omega
  have hnotle : ¬ 4 * b + l - j + 6 ≤ 6 := by omega
  have hle : 4 * b + l - j + 6 ≤ 12 := by omega
  have hsum : j + (4 * b + l - j + 6) - 6 = 4 * b + l := by omega
  have hdiv : (4 * b + l) / 4 = b := by omega
  have hmod : (4 * b + l) % 4 = l := by omega
  simp [modeForceFree, hne, hnotle, hle, hsum, hdiv, hmod]

#print axioms modeForceFree_plain
#print axioms modeForceFree_free
#print axioms modeForceFree_forced
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
