import SignLogCapMeterSegment2752
import SignLogCapPackedPrice2752

/-! See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Top.Mem.SignerHeap (signer_seek)
open SignerLog (image)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem tree_price (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h (fun u => u.pc = 0x1010)
      (Signer.Entry.treeState (tailEntry sk m)) 557373 6749766421 := by
  obtain ⟨L,z,_,_,start,_,_,front⟩ := signer_seek sk m h
  have suffixRun := walk_price h start
  have run := front.bind (final := fun u => u.pc = 0x1010)
    (b' := 176650) (o' := 6660718945) (by
      intro u eq
      cases eq
      exact suffixRun)
  exact run

theorem common_price (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h (fun u => u.pc = 0x1010)
      (Signer.Entry.treeState (tailEntry sk m)) 609051 7299987591 :=
  (tree_price sk m h).weaken (by decide) (by decide)

theorem packed_metered (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ tree tag, FixedSegment image h (PackedTopBack (tailEntry sk m) tree tag)
      (Signer.Entry.treeState (tailEntry sk m)) 609051 7299987591 :=
  packed_of_price (sk := sk) (m := m) (common_price sk m h) (fun _ pc => pc)

#print axioms tree_price
#print axioms common_price
#print axioms packed_metered
end Alias29.U2752.LogCap.BootProof
