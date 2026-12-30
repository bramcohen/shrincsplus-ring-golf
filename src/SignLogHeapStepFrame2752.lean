import SignLogHeapRuleSeek2752
import SignRouteOfferFrame
import VerificationFixedHash

/-! Shared search frames. See SignLogStepFrame2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached.Route.LowerCall (Safe Preserved)
set_option autoImplicit false

def queryBlocks (qs : List Query) : ℕ := (qs.map (fun q => q.blocks)).sum

def StepFrame (h : Hash) (s t : MachineState) (qs : List Query) (d : ℕ) : Prop :=
  HeadFrame s t ∧ Preserved s t ∧
    FixedSegment SignerLog.image h (Eq t) s (queryBlocks qs) d

variable {h : Hash} {s t u : MachineState} {qs rs : List Query} {d e k : ℕ}

theorem queryBlocks_append (xs ys : List Query) :
    queryBlocks (xs ++ ys) = queryBlocks xs + queryBlocks ys := by
  simp [queryBlocks]

theorem StepFrame.refl (h : Hash) (s : MachineState) : StepFrame h s s [] 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, .next rfl⟩

theorem StepFrame.weaken (p : StepFrame h s t qs d) (le : d ≤ e) : StepFrame h s t qs e :=
  ⟨p.1,p.2.1,p.2.2.weaken le_rfl le⟩

theorem StepFrame.trans (p : StepFrame h s t qs d) (r : StepFrame h t u rs e) :
    StepFrame h s u (qs ++ rs) (d + e) := by
  refine ⟨p.1.trans r.1,p.2.1.trans r.2.1,?_⟩
  rw [queryBlocks_append]
  exact p.2.2.bind fun _ eq => eq ▸ r.2.2

theorem StepFrame.ordinary (h : Hash) (run : Steps SignerLog.image s k d t)
    (head : HeadFrame s t) (keep : Preserved s t) : StepFrame h s t [] d := by
  refine ⟨head,keep,?_⟩
  simpa only [Nat.add_zero] using
    (FixedSegment.steps run (FixedSegment.next (h := h) (post := Eq t) rfl))

theorem StepFrame.noStores (h : Hash) (run : Steps SignerLog.image s k d t)
    (mem : t.mem = s.mem) : StepFrame h s t [] d :=
  .ordinary h run (.of_mem mem) (fun _ _ => by simp only [MachineState.getMem,mem])

theorem safe_gap {x : Word} (ok : Safe x) :
    (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat) ∧
    (x.toNat < 0x80000 ∨ 0xff6000 ≤ x.toNat) := by
  unfold Safe at ok
  omega

theorem preserved_one {p : Word} (lo : 0x80000 ≤ p.toNat) (hi : p.toNat < 0xff6000)
    (keep : ∀ x, x ≠ p → t.getMem x = s.getMem x) : Preserved s t := by
  intro x ok
  apply keep
  intro eq
  subst x
  have := safe_gap ok
  omega

#print axioms queryBlocks_append
#print axioms StepFrame.refl
#print axioms StepFrame.weaken
#print axioms StepFrame.trans
#print axioms StepFrame.ordinary
#print axioms StepFrame.noStores
#print axioms safe_gap
#print axioms preserved_one
end Alias29.U2752.LogHeap.Logical.Traverse
