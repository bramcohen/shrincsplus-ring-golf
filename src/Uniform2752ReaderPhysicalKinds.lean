import Uniform2752ReaderPhysicalHeader
import Uniform2752CoupledMiddle

/-! ReaderPlacementDesign2752 §1. Quarter sites do not depend on
activity. Middle candidates are inspected only on valid headers. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Uniform2754.Calls.Wire (Ring)
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 550

variable (active : Short2755.Primary.RootGame.FitsCert.P → Prop) {V : Type}

def kind (r : Ring) : MKind :=
  if isUnary active r then .unary else if isHalf active r then .half else .none

theorem unary_iff (r : Ring) : kind active r = .unary ↔ isUnary active r := by
  unfold kind
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

theorem half_iff (r : Ring) : kind active r = .half ↔ isHalf active r := by
  by_cases hu : isUnary active r
  · have hn : ¬ isHalf active r := fun h => hu.2.1.ne h.2.2.1
    simp [kind, hu, hn]
  · simp [kind, hu]

def quarters (raw : QData) : QData := {raw with isQ := isQuarter}

def middleData (dummy : V) (raw : MData V) : MData V :=
  { raw with
    kind := kind active
    cands := fun r => match kind active r with | .none => [] | _ => raw.cands r
    selU := fun r => match kind active r with | .unary => raw.selU r | _ => none
    sel := fun r => match kind active r with | .half => raw.sel r | _ => fun _ => dummy }

theorem q_test (Q : QData) {q : Query} {r : Ring} (e : Q.decode q = some r) : Q.isQ r := by
  unfold QData.decode at e
  split at e
  · next h => cases e; exact h.choose_spec.1
  · contradiction

theorem m_test (M : MData V) {q : Query} {r : Ring} (e : M.decode q = some r) :
    M.kind r = .unary ∨ M.kind r = .half := by
  unfold MData.decode at e
  split at e
  · next h => cases e; exact h.choose_spec.1
  · contradiction

theorem ring_inj : Function.Injective ringQuery := by
  intro r s h
  have e := congrArg (fun q : Query => q.2.toNat) h
  simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, Nat.mod_eq_of_lt s.bound] at e
  exact Ring.unique e

theorem separate (Q : QData) (dummy : V) (raw : MData V) (q : Query) :
    (quarters Q).decode q = none ∨ (middleData active dummy raw).decode q = none := by
  let M := middleData active dummy raw
  cases eq : (quarters Q).decode q with
  | none => exact Or.inl rfl
  | some r =>
    right
    change M.decode q = none
    cases em : M.decode q with
    | none => rfl
    | some s =>
      have h : r = s := ring_inj (((quarters Q).dec_enc q r eq).symm.trans (M.dec_enc q s em))
      subst s
      exfalso
      apply quarter_excludes (active := active) (q_test _ eq)
      exact (m_test _ em).imp (unary_iff active r).mp (half_iff active r).mp

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
