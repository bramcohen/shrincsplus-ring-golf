import Uniform2752InteriorJointModeWindow

/-! Match the filled ledger's flag matrices to the canonical mode decoder. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
set_option autoImplicit false

theorem canonical_flag_plain (k : Fin 3) (q : ℕ) (c : Case) (prev b : ℕ)
    (x : Dated.Flag) (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b) :
    x.plain = opMatIn k c prev (bandRates k q c) b x.f 0 := by
  rw [ledger_data_flags] at hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
  rfl

theorem canonical_flag_free (k : Fin 3) (q : ℕ) (c : Case) (prev b l : ℕ)
    (x : Dated.Flag) (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b)
    (hl : l < 4) (hstart : c.2.2 < 4 * b + l)
    (hend : 4 * b + l ≤ c.2.2 + 6) :
    x.free l = opMatIn k c prev (bandRates k q c) b x.f
      (4 * b + l - c.2.2) := by
  rw [ledger_data_flags] at hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
  change buildMatIn k c prev (bandRates k q c) b f 0 (2 ^ l) =
    buildMatIn k c prev (bandRates k q c) b f
      (modeForceFree c.2.2 b (4 * b + l - c.2.2)).1
      (modeForceFree c.2.2 b (4 * b + l - c.2.2)).2
  rw [modeForceFree_free c.2.2 b l hl hstart hend]

theorem canonical_flag_forced (k : Fin 3) (q : ℕ) (c : Case)
    (prev b l : ℕ) (x : Dated.Flag)
    (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b)
    (hl : l < 4) (hstart : c.2.2 < 4 * b + l)
    (hend : 4 * b + l ≤ c.2.2 + 6)
    (M : Uniform2752InteriorBandMatrix.MatIn) (hop : x.forced l = some M) :
    M = opMatIn k c prev (bandRates k q c) b x.f
      (4 * b + l - c.2.2 + 6) := by
  rw [ledger_data_flags] at hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
  change (if (blockSites (bandRates k q c) b f).getD l 0 ≠ 0 then
    some (buildMatIn k c prev (bandRates k q c) b f (l + 1) 0)
    else none) = some M at hop
  split_ifs at hop with hs
  · have heq := Option.some.inj hop
    subst M
    change buildMatIn k c prev (bandRates k q c) b f (l + 1) 0 =
      buildMatIn k c prev (bandRates k q c) b f
        (modeForceFree c.2.2 b (4 * b + l - c.2.2 + 6)).1
        (modeForceFree c.2.2 b (4 * b + l - c.2.2 + 6)).2
    rw [modeForceFree_forced c.2.2 b l hl hstart hend]
  · cases hop

#print axioms canonical_flag_plain
#print axioms canonical_flag_free
#print axioms canonical_flag_forced
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
