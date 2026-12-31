import Uniform2752ExposedRowsAdjusted

namespace Uniform2752.ExposedRows
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false

theorem physical_rows_iff {Raw Ans At As Ab Ao Z B : Type}
    (D : Finset Query)
    (law : ProbComp (Raw × (SecretKey × (D → Ans))))
    (T : Raw → SecretKey → At → (D → Ans) → Prop)
    (S : Raw → SecretKey → As → (D → Ans) → Prop)
    (F : Raw → SecretKey → Ab → (D → Ans) → Prop)
    (O : Raw → SecretKey → Ao → (D → Ans) → Prop)
    (prep : ProbComp Z) (key : Z → Raw × (SecretKey × (D → Ans))) (view : Z → B)
    (hm : evalSPMF (key <$> prep) = evalSPMF law) :
    let rows := decisionRows D law T S F O
    (∀ z ∈ support prep, ∀ w ∈ support prep, view z = view w →
      rows.record (key z) = rows.record (key w)) ↔
    ∃ decode : B → rows.B₀,
      (∀ z ∈ support prep, decode (view z) = rows.record (key z)) ∧
      evalSPMF ((fun z => (key z, decode (view z))) <$> prep) =
        evalSPMF rows.joint := by
  classical
  intro rows
  constructor
  · intro agree
    let empty : rows.B₀ :=
      ((fun _ : At => False), (fun _ : As => False),
       (fun _ : Ab => False), (fun _ : Ao => False))
    let decode : B → rows.B₀ := fun b =>
      if h : ∃ z ∈ support prep, view z = b then rows.record (key h.choose)
      else empty
    have reads (z : Z) (hz : z ∈ support prep) :
        decode (view z) = rows.record (key z) := by
      have h : ∃ w ∈ support prep, view w = view z := ⟨z, hz, rfl⟩
      unfold decode
      rw [dif_pos h]
      exact agree h.choose h.choose_spec.1 z hz h.choose_spec.2
    exact ⟨decode, reads,
      evalSPMF_joint_eq_of_exposed_prep D law T S F O prep key view decode hm reads⟩
  · rintro ⟨decode, reads, _⟩ z hz w hw same
    exact (reads z hz).symm.trans ((congrArg decode same).trans (reads w hw))

#print axioms physical_rows_iff
end Uniform2752.ExposedRows
