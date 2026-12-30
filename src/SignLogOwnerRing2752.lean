import SignLogOwnerFront2752
import SignLogPackPrefix2752
import SignMenuParameters2752

/-! Match the normalized owner's first jump and recover its menu
parameters. See SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High Degrees Parameters)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {v : MachineState} {sa : Salt} {a : BitVec 256} {p : Place}

theorem owner_jump (s : MachineState) (h : Hash) (pc : s.pc = 0x20ac) :
    Prefix image h ownerStop s (s.setPC 0x69cc) 1 := by
  have code : CodeAt image 0x20ac [0x1210406f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch image s = some (.base (.JAL .x0 0x4920)) :=
    (CodeAt.fetch code s pc).trans rfl
  apply Prefix.ordinary (by unfold ownerStop; rw [pc]; decide) op
  change some (s.setPC (s.pc + signExtend21 0x4920)) = _
  rw [pc]
  rfl

theorem owner_parameters (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (keep : High (initialState legacy2752 .sign input) v)
    (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    Parameters (ownerStart v sa a p target) ∧
      (ownerStart v sa a p target).getMem 4376 = (Attached.Route.height p).value ∧
      (ownerStart v sa a p target).getReg .x2 = 0x18d0 := by
  let u := pay v sa a p
  have high : High (initialState legacy2752 .sign input) u :=
    keep.trans fun x lo => pay_above v sa a p x (by omega)
  obtain ⟨w,run,_,_,base,_⟩ := Stores.to_attached (s := u) rfl rfl
  have eq : w = decode u := Stores.attached_eq (s := u) rfl rfl run
  have degrees := Degrees.from_loaded input high rfl rfl run
  obtain ⟨args,digest⟩ := pay_args v sa a p
  have height := (PathWire.owner_words (s := u) rfl rfl run args digest).1
  rw [eq] at degrees height base
  have params : Parameters (decode u) := Parameters.of_loaded input
    (keep.trans fun x lo => decode_above v sa a p x (by omega)) degrees
  have link : HT3.word (OwnerPath.height (PathWire.owner (PathWire.profile p))) =
      (Attached.Route.height p).value := by
    simp only [Attached.Route.height,PathWire.profile,Stores.profileNumber]
    split_ifs <;> rfl
  refine ⟨params.keep ?_ rfl,height.trans link,base⟩
  intro x lo
  exact install_above _ _ _ _ x (by omega)

#print axioms owner_jump
#print axioms owner_parameters
end Alias29.U2752.SignerLog.Scan.TargetStages
