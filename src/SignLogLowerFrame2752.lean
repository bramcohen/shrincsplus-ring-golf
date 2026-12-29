import SignLogCapFailurePrefix2752
import SignLogRetryHandoff2752
import SignLogLeafBuild2752

/-! See docs/reduction/SignLogLowerFrame2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure LowerFrame (s t : MachineState) : Prop where
  route : Attached.Route.Frame pathSeed s t
  log : Refusal.LogFrame s t

namespace LowerFrame
open Attached (Layer Handoff)
open Attached.Route (Keep Counter)
variable {s t u : MachineState} {h : Hash} {l : Layer}
  {r k j b : ℕ} {p : Lower.Pairs} {f : Stage}

theorem trans (a : LowerFrame s t) (d : LowerFrame t u) : LowerFrame s u :=
  ⟨fun x hx => (d.route x hx).trans (a.route x hx),
   fun i hi => (d.log i hi).trans (a.log i hi)⟩

private theorem fixed_word {x : Word} (hx : Keep pathSeed x) :
    LowerLeaf.All.Protected x := by
  unfold LowerLeaf.All.Protected
  rcases hx with (a|a)|a|a|a|a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at a
    omega
  · rcases a with a|(rfl|rfl)|pack
    · unfold SavedPath.region at a
      omega
    · decide
    · decide
    · have := pack.bounds; omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases a with a|a|rfl
    · omega
    · omega
    · decide

theorem leaf (a : Leaf.Built l h s t) : LowerFrame s t := by
  refine ⟨fun x hx => a.fixed x (fixed_word hx),?_⟩
  intro i hi
  apply a.fixed
  unfold LowerLeaf.All.Protected
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem full (a : LowerFrame s t) : Attached.Route.Frame retryExtra s t := by
  intro q hq
  rcases hq with w|m|(e|⟨i,hi,rfl⟩)|c
  · exact a.route q (.inl w)
  · exact a.route q (.inr (.inl m))
  · exact a.route q (.inr (.inr (.inl e)))
  · exact a.log i hi
  · exact a.route q (.inr (.inr (.inr c)))

theorem of_full (d : Attached.Route.Frame retryExtra s t) : LowerFrame s t := by
  refine ⟨?_,fun i hi => d _ (.inr (.inr (.inl (.inr ⟨i,hi,rfl⟩))))⟩
  intro q hq
  rcases hq with w|m|e|c
  · exact d q (.inl w)
  · exact d q (.inr (.inl m))
  · exact d q (.inr (.inr (.inl (.inl e))))
  · exact d q (.inr (.inr (.inr c)))

theorem handoff (a : Handoff l r k p s t) (path : PathWire.SamePads s t) : LowerFrame s t :=
  of_full (retry_handoff a path)

theorem retry (a : LowerFrame s t) (stack : t.getReg .x2 = 0x18d0) : RetryFrame s t :=
  (route_retry stack a.full).1

theorem failure (a : LowerFrame s t) (stack : t.getReg .x2 = 0x18d0)
    (pc : t.pc = failurePC f) (link : ExitLink image h s t j) (room : j + 45 ≤ b) :
    FailurePrefix h s f b :=
  ⟨t,j,link,room,pc,a.retry stack,fun q w => a.route q (.inr (.inr (.inl (.inl w))))⟩

end LowerFrame
end Alias29.U2752.SignerLog.Scan
