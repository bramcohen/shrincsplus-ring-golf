import LegacyImages2752
import IssuedSaltQuery2752

/-! The raw issued wire on the installed images.
The successful branch owes both verification paths for its packed bytes. -/
namespace Alias29.U2752.Signer.IssueWire
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire
noncomputable section
set_option autoImplicit false

abbrev Body := Salt × Issued.SplitSalt.Payload

def layout : Issued.SplitSalt.Layout :=
  ⟨0, 64, 64, 28, by decide, by decide, by decide, by decide⟩

def wire : Issued.Wire legacy2752.sizes.signature Salt Body :=
  Issued.SplitSalt.wire layout Issued.SplitSalt.raw

def accepts (h : Hash) (m : Message) (pk : PublicKey) (b : Body) (digest : BitVec 256) : Prop :=
  Issued.Path h (legacy2752.image .verify) False (fun x =>
    Issued.QueryAt (legacy2752.image .verify) (Issued.SplitSalt.ask m b.1) x ∧
    Issued.Path h (legacy2752.image .verify) False (Issued.Halt (legacy2752.image .verify))
      (writeHash x digest)) (initialState legacy2752 .verify (m, pk, wire.pack b))

theorem verify (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify legacy2752 wire h m pk (Issued.SplitSalt.ask m) (accepts h m pk) := by
  intro buf b parsed ok
  have packed : wire.pack b = buf := (Issued.SplitSalt.raw_exact layout buf b).mp parsed
  have salt : wire.salt buf = b.1 :=
    Issued.SplitSalt.read_parsed layout Issued.SplitSalt.raw parsed
  unfold accepts at ok
  rw [packed, ← salt] at ok
  exact ok

theorem stamp_same (b : Body) : wire.stamp b.1 b = b := rfl

end
end Alias29.U2752.Signer.IssueWire
