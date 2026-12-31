import Uniform2752ReaderPhysicalCells

/-! ReaderPlacementDesign2752 §§1–2. A failed format test at a valid
packed position sends the entire query to the recorded family. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf Uniform2754.Calls.Wire
open Short2755.Primary.RootGame.FitsCert (P)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 550

variable {V : Type} (active : P → Prop) (dummy : V) (Q : QData) (M : MData V) (R : RData)

theorem recorded_ring {p : P} {r : Ring} (pos : r.p = widen (packed p))
    (nq : ¬ isQuarter r) (nu : ¬ isUnary active r) (nh : ¬ isHalf active r) :
    ringQuery r ∈ (recordedData (quarters Q) (middleData active dummy M) R).cells := by
  refine (mem_recorded _ _ _ _).mpr ⟨⟨p, ring_block p r pos⟩, ?_, ?_⟩
  · cases e : (quarters Q).decode (ringQuery r) with
    | none => rfl
    | some s =>
      have he := ring_inj ((quarters Q).dec_enc _ s e)
      subst s
      exact False.elim (nq (q_test _ e))
  · cases e : (middleData active dummy M).decode (ringQuery r) with
    | none => rfl
    | some s =>
      have he := ring_inj ((middleData active dummy M).dec_enc _ s e)
      subst s
      rcases m_test _ e with h | h
      · exact False.elim (nu ((unary_iff active r).mp h))
      · exact False.elim (nh ((half_iff active r).mp h))

theorem malformed_unary {p : P} {r : Ring} (pos : r.p = widen (packed p))
    (degree : r.degree.val < 7) (bad : r.y ≠ 0 ∨ r.nonce ≠ 0) :
    ringQuery r ∈ (recordedData (quarters Q) (middleData active dummy M) R).cells := by
  apply recorded_ring active dummy Q M R pos
  · exact fun h => degree.ne h.2.2
  · exact fun h => bad.elim (fun h' => h' h.2.2.2) (fun h' => h' h.2.2.1)
  · exact fun h => degree.ne h.2.2.1

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
