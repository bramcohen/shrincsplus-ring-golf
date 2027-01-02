import Uniform2752InteriorJointLedgerBuild

/-! Exact mode decoding for the canonical joint ledger's emitted local operations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary
set_option autoImplicit false

/-- Filling the first-date mix preserves each canonical operation matrix. -/
theorem ledger_data_flags (l : Ledger) (q : ℕ) (c : Case) (b : ℕ) :
    (l.data q c).flags b =
      (labels b).map (fun f =>
        { { l.ops b f with f := f } with
          mix := Dated.sieveTable q (c.2.2 / 4) (l.menu f) }) := by
  simp [Ledger.data, Dated.fill, Ledger.base, List.map_map]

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

/-- The canonical envelope is zero outside the physical matrix window. -/
theorem upperPair_outside (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode n h : ℕ) (m : Bool)
    (hout : ¬ (n < Gather.size (opMatIn k c prev R b f mode) ∧
      h ≤ (opMatIn k c prev R b f mode).l)) :
    upperPair k c prev R b f mode n h m = ⟨0, 0⟩ := by
  let M := opMatIn k c prev R b f mode
  let cs := (Finset.range (Dated.before b + 1)).filter
    (fun c_in => Boundary.index b c_in = n)
  have hac : aCore M n h m = ⟨0, 0, 0⟩ := by
    simp only [aCore, if_neg hout]
  have htail (c_in : ℕ) (hc : c_in ∈ cs) :
      tailQuiet k c prev R b f mode c_in h m = 0 ∧
      tailLoud k c prev R b f mode c_in h m = 0 := by
    have hi : Boundary.index b c_in = n := (Finset.mem_filter.mp hc).2
    have hg : ¬ (Boundary.index b c_in < Gather.size M ∧ h ≤ M.l) := by
      rw [hi]
      exact hout
    constructor
    · simp [tailQuiet, hg, M]
    · simp [tailLoud, hg, M]
  have hq : (∑ c_in ∈ cs, tailQuiet k c prev R b f mode c_in h m) = 0 := by
    apply Finset.sum_eq_zero
    intro c_in hc
    exact (htail c_in hc).1
  have hl : (∑ c_in ∈ cs, tailLoud k c prev R b f mode c_in h m) = 0 := by
    apply Finset.sum_eq_zero
    intro c_in hc
    exact (htail c_in hc).2
  change ⟨(aCore M n h m).left +
      (∑ c_in ∈ cs, tailQuiet k c prev R b f mode c_in h m),
    (aCore M n h m).right +
      (∑ c_in ∈ cs, tailLoud k c prev R b f mode c_in h m)⟩ = ⟨0, 0⟩
  simp [hac, hq, hl]

#print axioms modeForceFree_plain
#print axioms modeForceFree_free
#print axioms modeForceFree_forced
#print axioms upperPair_outside
#print axioms ledger_data_flags
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
