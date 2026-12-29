import SignLogOwnerSalt2752
import SignLogRingEntry2752

/-! The wider startup frame includes the salt pad. Keep the owner
input and its initial one-step jump in the same statement. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open PathWire (profile ownerRow)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Primed (p : Place) (a : BitVec 256) (sa : Salt) (s : MachineState) : Prop where
  pc : s.pc = 0x69cc
  stack : s.getReg .x2 = 0x18d0
  height : s.getMem 4376 = (Attached.Route.height p).value
  parameters : Stores.Menu.Parameters s
  table : PathData.Table s
  slots : Buffers (profile p) (ownerRow a (profile p)) s
  salt : SaltWords sa s

theorem OwnerStartup.primed {sk : SecretKey} {m : Message} {h : Hash}
    {mark : Mark} {a : BitVec 256} {p : Place}
    (top : OwnerStartup sk m h)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    let s := ownerStart (evalWithAnswerFn h (startup sk m)) sa a p target
    Prefix image h ownerStop s (s.setPC 0x69cc) 1 ∧ Primed p a sa (s.setPC 0x69cc) := by
  intro s
  have span := top.span
  have high : Stores.Menu.High (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m)) := top.high
  have same : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [same] at span high
  have zero := (span 0x70010 (by decide) (by decide)).trans (salt_initial (sk,m))
  obtain ⟨params,ht,base⟩ := owner_parameters (sk,m) high sa a p target
  have buf := top.buffers sa target pick
  have salt := salt_start zero sa a p target
  refine ⟨owner_jump s h rfl,rfl,base,ht,?_,?_,?_,?_⟩
  · exact params.keep (fun _ _ => rfl) rfl
  · apply (PathData.loaded (sk,m)).transfer
    intro x lo _
    exact (install_above _ _ _ _ x (by omega)).trans
      ((decode_above _ _ _ _ x (by omega)).trans (high x (by omega)))
  · exact ⟨buf.path.move (fun _ _ _ => rfl) (fun _ _ => rfl),buf.empty.transfer (fun _ _ _ => rfl)⟩
  · exact ⟨salt.lo,salt.hi,salt.pad⟩

#print axioms OwnerStartup.primed
end Alias29.U2752.SignerLog.Scan.TargetStages
