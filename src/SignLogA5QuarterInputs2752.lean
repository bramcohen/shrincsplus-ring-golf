import SignLogA5QuarterSlices2752

/-! Read common degree bytes and both row operands. See SignLogA5Quarter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
open Signer.MenuMiss (degree row Hold FrameAt)
open Signer.MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {h : Height} {o i j k : ℕ}

structure MenuData (h : Height) (s t : MachineState) : Prop where
  labels : SameLabels h.value.toNat s t
  high : Stores.Menu.High s t
  degrees : ∀ j, j < 2 → degree t j = degree s j

theorem Front.menuData {x : Paid} {a b d w z m : MachineState} {y : ℕ}
    (f : Front x d w y z m a b) (held : Held a b s t)
    (labels : SameLabels (height x.p).value.toNat s t) : MenuData (height x.p) s t := by
  refine ⟨labels,f.commonTable held,?_⟩
  intro j hj
  have digit := f.pair.rows j (by omega) 6 (by decide)
  rw [f.pair.first.ready.digit j (by omega),f.pair.second.ready.digit j (by omega)] at digit
  rw [degree,degree,held.left 5120 (by decide),held.right 5120 (by decide)]
  obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
  all_goals exact congrArg BitVec.toNat digit

theorem MenuData.move (f : MenuData h s t) (l : KeptCopy s u) (r : KeptCopy t v) :
    MenuData h u v := by
  refine ⟨f.labels.move (by cases h <;> decide) l r,?_,?_⟩
  · intro a ha
    exact (r.inputs a (by omega)).trans ((f.high a ha).trans (l.inputs a (by omega)).symm)
  · intro j hj
    rw [degree,degree,r.inputs 5120 (by decide),l.inputs 5120 (by decide)]
    exact f.degrees j hj

theorem MenuData.loads (f : MenuData h s t) (ho : o < h.count) (hi : i < 2) (hj : j < 2) :
    load t (Signer.MenuMiss.row o i j) = load s (Signer.MenuMiss.row o i j) ∧
    load t (Signer.MenuMiss.row o i j + 32) = load s (Signer.MenuMiss.row o i j + 32) := by
  have atIndex (m : ℕ) (hm : m < 8*h.count) :
      load t (Row2.dst .labels m) = load s (Row2.dst .labels m) := by
    have eq := f.labels m hm
    have z := eq 0 (.inl rfl)
    rw [BitVec.add_zero] at z
    unfold load
    rw [show t.getMem (Row2.dst .labels m) = s.getMem (Row2.dst .labels m) from z,
      show t.getMem (Row2.dst .labels m+8) = s.getMem (Row2.dst .labels m+8)
        from eq 8 (.inr (.inl rfl)),
      show t.getMem (Row2.dst .labels m+16) = s.getMem (Row2.dst .labels m+16)
        from eq 16 (.inr (.inr rfl))]
  let m := 2*(4*o+2*i+j)
  have left : Signer.MenuMiss.row o i j = Row2.dst .labels m := by
    unfold Signer.MenuMiss.row Signer.MenuMiss.w Row2.dst Row2.word
    congr 1
    unfold m
    omega
  have right : Signer.MenuMiss.row o i j + 32 = Row2.dst .labels (m+1) := by
    change Signer.MenuMiss.w _ + Signer.MenuMiss.w 32 = _
    rw [Signer.MenuMiss.add,Row2.dst]
    unfold Signer.MenuMiss.w Row2.word
    congr 1
    unfold m
    omega
  rw [right,left]
  exact ⟨atIndex m (by unfold m; omega),atIndex (m+1) (by unfold m; omega)⟩

namespace QuarterPath
open Signer.MenuMiss (Safe SafeAt menu)
theorem copy (f : FrameAt o i s t) (ho : o < 64) : KeptCopy s t := by
  refine ⟨fun q hq => f q (.inl ?_),fun q lo hi => f q (.inl ?_)⟩ <;>
    unfold Safe menu <;> omega

theorem stable (f : FrameAt o i s t) (ho : o < 64) : StableWords s t := by
  constructor
  · intro q hq
    apply f
    left
    unfold LogCap.OwnerPass.ownerRegion at hq
    unfold Safe menu
    omega
  all_goals apply f; left; unfold Safe menu; simp <;> omega

def blocks : Walk.Blocks := [(0x6e30,Signer.MenuMiss.code)]

theorem oldCode : Walk.Placed Signer.image blocks := ⟨Signer.MenuMiss.code_at,trivial⟩
theorem newCode : Walk.Placed image blocks :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem quiet {n c : ℕ} (p : Uniform2752.Digest.Place) (q : Hash)
    (run : Steps Signer.image s n c t) (check : Walk.ownerCheck blocks n s.pc)
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) :
    good q Issue.ownerStop (.leaf p) s t n := by
  have steps := Walk.ownerSteps oldCode newCode check run le_rfl
  have path := drySteps (Issue.OwnerExit.stopped q steps out) steps
  exact ⟨path.1,[],path.2,by simp⟩

#print axioms copy
#print axioms stable
#print axioms oldCode
#print axioms newCode
#print axioms quiet
end QuarterPath
#print axioms Front.menuData
#print axioms MenuData.move
#print axioms MenuData.loads
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
