import VerificationFixedHash

/-! A priced run reaching its postcondition. See SignLogLiveWalk2752.md. -/
namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

inductive LiveSegment (image : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → Nat → Nat → Prop where
  | next {s} (hp : post s) : LiveSegment image h post s 0 0
  | steps {s t k c b o} (run : Steps image s k c t) (tail : LiveSegment image h post t b o) :
      LiveSegment image h post s b (c + o)
  | hash {s b o} (hf : fetch image s = some (.base .ECALL))
      (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true)
      (tail : LiveSegment image h post (writeHash s (h (hashInput s))) b o) :
      LiveSegment image h post s ((hashInput s).blocks + b) o
  | weaken {s b o B O} (run : LiveSegment image h post s b o) (hb : b ≤ B) (ho : o ≤ O) :
      LiveSegment image h post s B O

namespace LiveSegment
variable {image : Image} {h : Hash} {post final : MachineState → Prop}
  {s : MachineState} {b o : Nat}

theorem bind {b' o' : Nat} (run : LiveSegment image h post s b o)
    (tail : ∀ t, post t → LiveSegment image h final t b' o') :
    LiveSegment image h final s (b + b') (o + o') := by
  induction run with
  | next hp => simpa using tail _ hp
  | steps run _ ih => rw [Nat.add_assoc]; exact .steps run ih
  | hash hf h0 hv _ ih => rw [Nat.add_assoc]; exact .hash hf h0 hv ih
  | weaken _ hb ho ih => exact ih.weaken (Nat.add_le_add_right hb _) (Nat.add_le_add_right ho _)

theorem fixed (run : LiveSegment image h post s b o) : FixedSegment image h post s b o := by
  induction run with
  | next hp => exact .next hp
  | steps step _ ih => exact .steps step ih
  | hash op mode valid _ ih => exact .hash op mode valid ih
  | weaken _ hb ho ih => exact ih.weaken hb ho

#print axioms bind
#print axioms fixed
end LiveSegment
end ShrincsGolf.Riscv
