import MenuChainRun2752
import SignLogImage2752
import Uniform2752TracePrefix

/-! A complete quarter or half chain on the failure-log signer.
The selected degree changes the saved triple, not the eight requests. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignLoop.Counter (TPrefix)
open Signer.MenuChain
set_option autoImplicit false

namespace Signer.MenuChain.Traced

variable {im : Image} {q : Hash} {s t : MachineState} {xs ys : List Query}
  {n b c B C : Nat} {post : MachineState → Prop}

theorem prepend (path : Traced im q s n b c t xs) (tail : TPrefix im q post t ys B C) :
    TPrefix im q post s (xs ++ ys) (b+B) (c+C) := by
  induction path generalizing ys B C with
  | steps run => simpa only [Nat.zero_add, List.nil_append] using TPrefix.steps run tail
  | request op mode valid one =>
    simpa only [one, Nat.zero_add, List.singleton_append] using
      TPrefix.hash ⟨op,mode,valid,rfl⟩ tail
  | trans _ _ left right =>
    rw [List.append_assoc, Nat.add_assoc, Nat.add_assoc]
    exact left (right tail)

theorem toTPrefix (path : Traced im q s n b c t xs) : TPrefix im q (Eq t) s xs b c := by
  simpa only [List.append_nil, Nat.add_zero] using
    path.prepend (TPrefix.next (post := Eq t) rfl)

end Signer.MenuChain.Traced

namespace SignerLog.MenuChain

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem code_at : CodeAt image 0x7028 Signer.MenuChain.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- From the two input registers through the return to x1, with the
actual saved triple and all requests determined by the incoming state. -/
theorem run {s : MachineState} {hdr dest : Word} {base d nonce : Nat}
    (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ t, Traced image q s 243 8 259 t (queries q s hdr base nonce) ∧
      TPrefix image q (Eq t) s (queries q s hdr base nonce) 8 259 ∧
      Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨t,path,done⟩ := runAt code_at q h
  exact ⟨t,path,path.toTPrefix,done⟩

#print axioms run
end SignerLog.MenuChain
end Alias29.U2752
