import SignLogRingSeek2752
import SignLogOwnerStored2752
import SignHeadSources

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open PathWire (profile ownerRow observed Siblings Linked MenuLinks)
open OwnerFinish (capacity SourceBounds)
open OwnerCodec (tip)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {sa : Salt} {s t : MachineState} {p : Place} {a : BitVec 256} {hash : Hash}
    {r : ℕ} {ps : Lower.Pairs}

theorem SaltWords.value (salt : SaltWords sa s) : (Signer.PackValue.triple s.mem 0).toNat = sa.val := by
  change (s.getMem 0x70010 ++ (s.getMem 0x70008 ++ s.getMem 0x70000)).toNat = _
  rw [salt.pad,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70008 ++ s.getMem 0x70000).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70000).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl,
    salt.lo,salt.hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have small := ZMod.val_lt sa
  omega

private theorem positive (k : Fin 4) (i : ℕ) (lo : 69 ≤ i) (hi : i < 144) :
    0 < capacity k i := by
  by_cases early : i < 133
  · let j : Fin 131 := ⟨i-2,by omega⟩
    rw [show i = 2+j.val by dsimp only [j]; omega,OwnerFinish.mark_capacity]
    decide
  have late : ∀ m : Fin 4, ∀ j : Fin 11, 0 < capacity m (133+j.val) := by decide +kernel
  let j : Fin 11 := ⟨i-133,by omega⟩
  rw [show i = 133+j.val by dsimp only [j]; omega]
  exact late k j

def RingFields (k : Fin 4) (s : MachineState) :=
  ∀ i, i = 1 ∨ 4 ≤ i ∧ i < 48 → (Signer.PackValue.triple s.mem i).toNat < capacity k i

theorem Prepared.sources (ready : Prepared p a sa s) (ring : RingFields (profile p) s)
    (data : Attached.Route.HeadTrail.Opening (tip r ps s)) :
    SourceBounds (profile p) (tip r ps s) := by
  have zero := ready.buffers.empty
  refine ⟨?_,data.halfMark,data.quarterMark,data.nonce,
    zero 0x70cf8 (by decide) (by decide),zero 0x70d00 (by decide) (by decide),data.choices⟩
  intro i hi ne2 ne3 _ whereAt
  change (Signer.PackValue.triple s.mem i).toNat < _
  rcases whereAt with low|high
  · by_cases first : i = 0
    · subst i
      have size : ∀ k : Fin 4, capacity k 0 = 2^92 := by decide +kernel
      rw [ready.salt.value,size]
      exact ZMod.val_lt _
    exact ring i (by omega)
  rw [zero.field high hi]
  exact positive _ i high hi

local notation "picked" => ownerRow a (profile p)
local notation "paths" => observed (profile p) picked s

theorem Prepared.typed (ready : Prepared p a sa s)
    (pair : Pair (regs s)) (links : Linked (profile p) picked s)
    (menu : MenuLinks (tip picked paths s)) (small : Siblings (profile p) picked paths s)
    (ring : RingFields (profile p) s) (data : Attached.Route.HeadTrail.Opening (tip picked paths s))
    (done : Done (OwnerFinish.tree (PathWire.owner (profile p))) s t (hash (query s)))
    (selected : t.getReg .x10 = 1) : Typed t :=
  ready.buffers.path.typed ready.header done selected pair links menu small
    ((ready.sources ring data).ranges _)

#print axioms SaltWords.value
#print axioms Prepared.sources
#print axioms Prepared.typed
end Alias29.U2752.SignerLog.Scan.TargetStages
