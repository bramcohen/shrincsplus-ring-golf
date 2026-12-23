import ReadBufferWrite
import DataBaseMono

/-! UNTESTED. Under a valid layout, `readOutput` returns the typed value just written at the
public key (keygen) or signature (sign) buffer. Alignment and bounds come from `LayoutValid`
alone. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem readOutput_keygen_write (s : MachineState) (sizes : Sizes) (layout : Layout)
    (image : Image) (h : LayoutValid layout sizes image) (pk : PublicKey) :
    readOutput sizes layout .keygen
      (s.writeBytesAsWords (BitVec.ofNat 64 layout.publicKey) (bytes pk)) = pk := by
  obtain ⟨ha, hs⟩ := h.1 (layout.publicKey, 16) (by simp [layoutBuffers])
  have hd := dataBase_le_memory image
  unfold MEMORY_BYTES at hd
  have h64 : 2 ^ 24 < 2 ^ 64 := by decide
  exact readBuffer_writeBytesAsWords s layout.publicKey 16 pk ha (by simp only at hs; omega)

theorem readOutput_sign_write (s : MachineState) (sizes : Sizes) (layout : Layout)
    (image : Image) (h : LayoutValid layout sizes image) (sig : Bytes sizes.signature) :
    readOutput sizes layout .sign
      (s.writeBytesAsWords (BitVec.ofNat 64 layout.signature) (bytes sig)) = sig := by
  obtain ⟨ha, hs⟩ := h.1 (layout.signature, sizes.signature) (by simp [layoutBuffers])
  have hd := dataBase_le_memory image
  unfold MEMORY_BYTES at hd
  have h64 : 2 ^ 24 < 2 ^ 64 := by decide
  exact readBuffer_writeBytesAsWords s layout.signature sizes.signature sig ha
    (by simp only at hs; omega)

#print axioms readOutput_keygen_write
end ShrincsGolfCandidate.S2795.Machine.Base
