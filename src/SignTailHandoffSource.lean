import SignTailHandoff
import SignTailLowerSource

/-! Statement and proofs; built by the lead before landing.

The path address of a lower-layer handoff of the verifier is the last slot of its group, at the
repeat `count - 1`. The signer source of that address is the lower node of the same layer at strip
index 0, so the low guard and the exact sibling of the handoff hold for that node under the
matching residue. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
open PathWire (slot start count lowerNode)
set_option autoImplicit false

private theorem handoff_val : ∀ (a b : Fin 2) (g : Fin 4),
    (Verifier.PathBudget.handoff ⟨a.val + 2 * b.val, by omega⟩ g).val =
      PathSlots.first a b g.castSucc + (PathSlots.count a b g.castSucc - 1) := by
  decide +kernel

private theorem count_pos_group : ∀ (a b : Fin 2) (g : Fin 5), 0 < PathSlots.count a b g := by
  decide +kernel

theorem handoff_source {p : Place} {s : MachineState} (e : OwnerCodec.Earlier p s) (r : Nat)
    (ps : Pairs) (a b : Fin 2) (hk : PathWire.profile p = ⟨a.val + 2 * b.val, by omega⟩)
    (i : Fin 3) (l : Layer) (hl : PathWire.lowerGroup l = i.succ.castSucc) :
    e.Source r ps (Verifier.PathBudget.handoff (PathWire.profile p) i.succ)
      (lowerNode p l (e.pairs l) (e.lowerIn l) 0) := by
  have pos := count_pos_group a b (PathWire.lowerGroup l)
  have src := lower_source e r ps a b hk l
    (j := PathSlots.count a b (PathWire.lowerGroup l) - 1) (by omega)
  have cnt : PathSlots.count a b (PathWire.lowerGroup l) = count (PathWire.profile p) l := by
    rw [hk]
    exact (PathWire.slots_reversed a b l).2.symm
  have q0 : count (PathWire.profile p) l - 1 - (PathSlots.count a b (PathWire.lowerGroup l) - 1) = 0 := by
    omega
  rw [q0] at src
  have idx : Verifier.PathBudget.handoff (PathWire.profile p) i.succ =
      ⟨PathSlots.first a b (PathWire.lowerGroup l) +
        (PathSlots.count a b (PathWire.lowerGroup l) - 1),
        (PathWire.slot_align a b l (j := PathSlots.count a b (PathWire.lowerGroup l) - 1)
          (by omega)).2⟩ := by
    apply Fin.ext
    show _ = PathSlots.first a b (PathWire.lowerGroup l) +
      (PathSlots.count a b (PathWire.lowerGroup l) - 1)
    rw [hk, handoff_val a b i.succ, hl]
  rw [idx]
  exact src

#print axioms handoff_source
end Alias29.U2752.Signer.Scan

namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Layer Pairs)
open PathWire (profile)
set_option autoImplicit false

theorem handoff_lower {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) (i : Fin 3) (l : Lower.Layer)
    (hl : PathWire.lowerGroup l = i.succ.castSucc) (x : BitVec 128)
    (label : x.toNat % 2^120 % Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ) =
      (let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l) 0
       value y.1 y.2) % 2^120 %
        Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ)) :
    let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l) 0
    Verifier.PathLast.low sig i x < 2^120 ∧ Verifier.PathLast.sibling sig i x = value y.1 y.2 :=
  handoff_sibling f src i (handoff_source f.prior.earlier r ps a b hk i l hl) x label

#print axioms handoff_lower
end Alias29.U2752.Signer.Scan.Attached.Route.Records
