import SignLogResumePath2752
import SignLogLeafBuild2752
import SignMenuRouteFrame

/-! See docs/reduction/SignLogLowerFrame2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure LowerFrame (s t : MachineState) : Prop where
  route : Attached.Route.Frame SavedPath.region s t
  log : Refusal.LogFrame s t

namespace LowerFrame
open Attached (Layer Handoff markBase)
open Attached.Route (Keep Counter Fields)
variable {s t u : MachineState} {h : Hash} {l : Layer}
  {r k j b : ℕ} {p : Lower.Pairs} {f : Stage}

theorem trans (a : LowerFrame s t) (d : LowerFrame t u) : LowerFrame s u :=
  ⟨fun x hx => (d.route x hx).trans (a.route x hx),
   fun i hi => (d.log i hi).trans (a.log i hi)⟩

private theorem fixed_word {x : Word} (hx : Keep SavedPath.region x) :
    LowerLeaf.All.Protected x := by
  unfold LowerLeaf.All.Protected
  rcases hx with (a|a)|a|a|a|a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at a
    omega
  · unfold SavedPath.region at a
    omega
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

theorem handoff (a : Handoff l r k p s t) : LowerFrame s t := by
  refine ⟨Attached.Route.Frame.handoff SavedPath.retained a,?_⟩
  intro i hi
  apply a.frame
  have small : 0x58200 ≤ (BitVec.ofNat 64 (0x58200 + 8*i)).toNat ∧
      (BitVec.ofNat 64 (0x58200 + 8*i)).toNat < 0x59000 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have bound : 0x59000 ≤ markBase l := by cases l <;> decide
  refine ⟨⟨.inl (by omega),?_⟩,?_,.inl (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e) <;> rw [e] at small <;> cases l <;> exact absurd small (by decide)
  · intro e
    rw [e] at small
    exact absurd small (by decide)

theorem retry (a : LowerFrame s t) (stack : t.getReg .x2 = 0x18d0) : RetryFrame s t := by
  refine ⟨stack,?_⟩
  intro x hx
  rcases hx with w|(m|m|⟨i,hi,rfl⟩)|c
  · exact a.route.retry x (.inl w)
  · exact a.route.retry x (.inr (.inl m))
  · exact a.route.retry x (.inr (.inr m))
  · exact a.log i hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact a.route.counter _ (by unfold Counter; decide)
                    | exact a.route.fields _ (by unfold Fields; decide)

theorem failure (a : LowerFrame s t) (stack : t.getReg .x2 = 0x18d0)
    (pc : t.pc = failurePC f) (link : ExitLink image h s t j) (room : j + 45 ≤ b) :
    FailurePrefix h s f b :=
  ⟨t,j,link,room,pc,a.retry stack,fun q w => a.route q (.inr (.inr (.inl w)))⟩

end LowerFrame
end Alias29.U2752.SignerLog.Scan
