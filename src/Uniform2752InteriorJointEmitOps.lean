import Uniform2752InteriorJointFlagOps

/-! Every emitted operation uses the same mode as the canonical envelope. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
set_option autoImplicit false

theorem canonical_emit_matrix (k : Fin 3) (q : ℕ) (c : Case)
    (prev b l : ℕ) (x : Dated.Flag)
    (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b)
    (hl : l < 4) (p : ℕ × Uniform2752InteriorBandMatrix.MatIn)
    (hp : p ∈ Dated.emit c b x l) :
    p.2 = opMatIn k c prev (bandRates k q c) b x.f p.1 := by
  let d := 4 * b + l - c.2.2
  by_cases hg : c.2.2 < 4 * b + l ∧
      4 * b + l ≤ c.2.2 + (if c.1 then 2 else 6)
  · have hend : 4 * b + l ≤ c.2.2 + 6 := by
      cases hc : c.1 <;> simp [hc] at hg <;> omega
    have hlist : Dated.emit c b x l =
        (d, x.free l) ::
          (match x.forced l with
          | none => []
          | some op => [(d + 6, op)]) := by
      simp [Dated.emit, d, hg]
    rw [hlist] at hp
    rcases List.mem_cons.mp hp with he | he
    · subst p
      exact canonical_flag_free k q c prev b l x hx hl hg.1 hend
    · cases hforce : x.forced l with
      | none => simp [hforce] at he
      | some M =>
        have hp' : p = (d + 6, M) := by simpa [hforce] using he
        subst p
        exact canonical_flag_forced k q c prev b l x hx hl hg.1 hend M hforce
  · simp [Dated.emit, hg] at hp

theorem canonical_flag_locals (k : Fin 3) (q : ℕ) (c : Case)
    (prev b : ℕ) (x : Dated.Flag)
    (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b)
    (p : ℕ × Uniform2752InteriorBandMatrix.MatIn)
    (hp : p ∈ (Dated.flagSrc c b x).locals) :
    p.2 = opMatIn k c prev (bandRates k q c) b x.f p.1 := by
  change p ∈ (List.range 4).flatMap (Dated.emit c b x) at hp
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp hp
  exact canonical_emit_matrix k q c prev b l x hx (List.mem_range.mp hl) p he

theorem canonical_flag_matrix (k : Fin 3) (q : ℕ) (c : Case)
    (prev b : ℕ) (x : Dated.Flag)
    (hx : x ∈ ((jointLedgers k q c prev).data q c).flags b)
    (p : ℕ × Uniform2752InteriorBandMatrix.MatIn)
    (hp : p ∈ (0, x.plain) :: (Dated.flagSrc c b x).locals) :
    p.2 = opMatIn k c prev (bandRates k q c) b x.f p.1 := by
  rcases List.mem_cons.mp hp with he | he
  · subst p
    exact canonical_flag_plain k q c prev b x hx
  · exact canonical_flag_locals k q c prev b x hx p he

#print axioms canonical_emit_matrix
#print axioms canonical_flag_locals
#print axioms canonical_flag_matrix
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
