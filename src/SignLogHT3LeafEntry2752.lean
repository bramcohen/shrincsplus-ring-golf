import SignLogHT3LeafSeek2752
import SignLogHT3Builder2752
import SignLogTopCallCode
import SignLogTopFramesCode
import SignLogImage2752

/-! The actual signer loader up to the first seek. See SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub top_call_code top_frames_code code_length)
open SignerLog.HT3Return (topCut)
open SignerLog.LeafSeek (Stay)
open Signer.Entry (treeState)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

theorem leaf_stays (h : Hash) (a : MachineState) (pc : a.pc = 0x5e04)
    (z : a.getReg .x11 = 0) : Stay Signer.image h a 31165283 := by
  intro j hj
  have inside := SignerLog.HT3Builder.within h pc z j hj
  refine ⟨SignerLog.HT3Clear.fetch_eq inside,?_,?_⟩
  · have lo := inside.1
    intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · have lo := inside.1
    rintro (eq|eq) <;> rw [eq] at lo <;> exact absurd lo (by decide)

theorem seek_loaded {E : MachineState} {sk : SecretKey} (h : Hash)
    (stay : ∀ (a : MachineState), a.pc = 0x5e04 → a.getReg .x11 = 0 →
      Stay Signer.image h a 31165283) (key : readBuffer E 0 32 = sk) :
    Seek E (treeState E) sk h :=
  seek_of_tree (E := E) (S := treeState E) top_call_code top_frames_code code_length stay
    rfl rfl rfl rfl rfl key

theorem signer_seek (sk : SecretKey) (m : Message) (h : Hash) :
    Seek (initialState sub .sign (sk,m)) (treeState (initialState sub .sign (sk,m))) sk h := by
  have init := loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
    .sign (sk,m) SignerLog.size_lt_limit
  have reads : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) := init.inputs
  exact seek_loaded h (leaf_stays h) (Prod.mk.inj reads).1

#print axioms leaf_stays
#print axioms signer_seek
end Alias29.U2752.Top.Mem.SignerHeap
