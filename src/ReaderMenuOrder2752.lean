import ReaderMenuLevels2752

/-! See ReaderMenuLabels2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier.Forward (seed direction route)
open Uniform2752.Digest (Accepted)
open Signer.MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {A : Accepted} {D : Alias29.U2752.Verifier.RingWalk.Inputs} {s a : MachineState}
  {P : Bool → Word} {q : Hash}

def rowStart (A : Accepted) :=
  Alias29.U2752.Signer.MenuMiss.row (seed A) (direction (route A) 0) (direction (route A) 1)

def quartersAt (A : Accepted) (s : MachineState) (P : Bool → Word) :=
  belowHalf s P (pickSide A 0)

theorem Levels.quarterOrder (m : Levels q D.header (seed A) a s P)
    (degree : Alias29.U2752.Signer.MenuMiss.degree a 1 = Alias29.U2752.Verifier.Forward.value A 1)
    (mark : D.mark 1 = nodeOf (load s (quartersAt A s P (!pickSide A 1)+24)))
    (nonce : D.nonce = BitVec.ofNat 64
      (s.getWord32 (quartersAt A s P (pickSide A 1)+48)).toNat <<< (32 : ℕ)) :
    Alias29.U2752.Verifier.RingWalk.ordered q A D 1
      (Alias29.U2752.Verifier.RingWalk.parent q A D 1 (tipNode a (rowStart A),tipNode a (rowStart A+32))) =
        (tipNode s (quartersAt A s P false),tipNode s (quartersAt A s P true)) := by
  obtain ⟨n,own,key⟩ := m.lower (pickSide A 0) (pickSide A 1)
  obtain ⟨_,other,_⟩ := m.lower (pickSide A 0) (!pickSide A 1)
  rw [(sideValue A 0).1,(sideValue A 1).1] at own
  rw [(sideValue A 0).1,(sideValue A 1).2] at other
  have stamp : D.nonce = BitVec.ofNat 64 n.val <<< (32 : ℕ) := by
    unfold quartersAt at nonce
    rw [key] at nonce
    exact nonce
  exact orderAt (D := D) (A := A) (j := 1) (quartersAt A s P)
    (own.parentAt (D := D) (by decide : 1 < 2) (quarterBases A).1 (quarterTag A D n.isLt stamp))
    (other.siblingAt (D := D) (by decide : 1 < 2) (quarterBases A).2 degree mark)

theorem Levels.halfOrder (m : Levels q D.header (seed A) a s P)
    (degree : Alias29.U2752.Signer.MenuMiss.degree a 0 = Alias29.U2752.Verifier.Forward.value A 0)
    (mark : D.mark 0 = nodeOf (load s (P (!pickSide A 0)+24))) :
    Alias29.U2752.Verifier.RingWalk.ordered q A D 0
      (Alias29.U2752.Verifier.RingWalk.parent q A D 0
        (tipNode s (quartersAt A s P false),tipNode s (quartersAt A s P true))) =
          (tipNode s (P false),tipNode s (P true)) := by
  have own := m.upper (pickSide A 0)
  have other := m.upper (!pickSide A 0)
  rw [(sideValue A 0).1] at own
  rw [(sideValue A 0).2] at other
  exact orderAt (D := D) (A := A) (j := 0) P
    (own.parentAt (D := D) (by decide : 0 < 2) (halfBases A).1 (halfTag A D))
    (other.siblingAt (D := D) (by decide : 0 < 2) (halfBases A).2 degree mark)

#print axioms rowStart
#print axioms quartersAt
#print axioms Levels.quarterOrder
#print axioms Levels.halfOrder
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
