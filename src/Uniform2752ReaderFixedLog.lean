import Uniform2752ReaderLogRecord
import SecurityClose2752

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open _root_.Alias29.U2752
open _root_.Uniform2752.Reuse.Mask
open ShrincsGolf (Adversary SecretKey)

def UniformRows {a : Adversary images2752.sizes} {Q : ℕ} (r : LogReader a Q) : Prop :=
  ∀ ρ sk, r.Ut ρ sk = r.Ut referenceTable 0 ∧
    r.Us ρ sk = r.Us referenceTable 0 ∧
    r.Ub ρ sk = r.Ub referenceTable 0 ∧
    r.Uo ρ sk = r.Uo referenceTable 0

theorem unitRecord_iff {a : Adversary images2752.sizes} {Q : ℕ} (r : LogReader a Q) :
    Nonempty (RowFactors (D := r.Dm) (fun _ => ()) r.Ut r.Us r.Ub r.Uo) ↔ UniformRows r := by
  constructor
  · rintro ⟨f⟩ ρ sk
    exact ⟨(congrFun (congrFun f.top ρ) sk).trans
        (congrFun (congrFun f.top referenceTable) 0).symm,
      (congrFun (congrFun f.suffix ρ) sk).trans
        (congrFun (congrFun f.suffix referenceTable) 0).symm,
      (congrFun (congrFun f.branch ρ) sk).trans
        (congrFun (congrFun f.branch referenceTable) 0).symm,
      (congrFun (congrFun f.owner ρ) sk).trans
        (congrFun (congrFun f.owner referenceTable) 0).symm⟩
  · intro h
    refine ⟨⟨fun _ => 0, ?_, ?_, ?_, ?_⟩⟩
    · exact funext fun ρ => funext fun sk => (h ρ sk).1
    · exact funext fun ρ => funext fun sk => (h ρ sk).2.1
    · exact funext fun ρ => funext fun sk => (h ρ sk).2.2.1
    · exact funext fun ρ => funext fun sk => (h ρ sk).2.2.2

abbrev FixedLog (a : Adversary images2752.sizes) (Q : ℕ) :=
  Σ r : LogReader a Q,
    RowFactors (D := r.Dm) (fun _ => ()) r.Ut r.Us r.Ub r.Uo

noncomputable def fromFixedLog (same : images2752 = SignerLog.sub)
    (supply : ∀ (a : Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (FixedLog a Q))
    (a : Adversary images2752.sizes) (Q : ℕ)
    (lo : 380724 ≤ Q) (hi : Q - 2 ≤ 2^127) : Reader2752 a Q :=
  let z := Classical.choice (supply a Q lo hi)
  z.1.ofRecord (fun _ => ()) z.2 same

#print axioms unitRecord_iff
#print axioms fromFixedLog
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

namespace Alias29.U2752
open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P

theorem security_of_uniform_rows
    (supply : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → ∃ r : LogReader a Q, UniformRows r)
    (hM1 : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen sk)) :
    images2752.Security := by
  refine images2752_security (fromFixedLog SignerLog.sub_eq.symm ?_) hM1 hH1 hkg
  intro a Q lo hi
  obtain ⟨r, h⟩ := supply a Q lo hi
  obtain ⟨f⟩ := (unitRecord_iff r).mpr h
  exact ⟨⟨r, f⟩⟩

#print axioms security_of_uniform_rows
end Alias29.U2752
