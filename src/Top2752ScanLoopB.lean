import Top2752ScanMoreB
import Top2752ScanTips
import Top2752ScanFill

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

structure Ch where
  X : List Ent
  Y : List Ent
  tX : List Ent
  tY : List Ent
  lX : Nat → Ent → Nat × Nat
  lY : Nat → Ent → Nat × Nat
  cX : Nat
  cY : Nat

def runB (P : Nat) (K : Ch) :=
  moreB P (capAt P) (K.X ++ K.tX) (K.Y ++ K.tY) K.X K.Y

def mu (P : Nat) (K : Ch) (es : List Ent) (s : Nat) : Nat :=
  (capAt P - es.length) + (K.X.length + K.Y.length - s)

/-! ### Frame facts -/

private theorem big3 : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem frame_ne {i j o o' : Nat} (hi : i < 824) (hj : j < 824) (ho : o < 64) (ho' : o' < 64)
    (h : i ≠ j ∨ o ≠ o') : frameAt i o ≠ frameAt j o' := fun e => by
  have := congrArg BitVec.toNat e
  rw [frame_nat hi ho, frame_nat hj ho'] at this
  omega

theorem node_keep24 {m m' : MachineState} {j c : Nat} {es : List Ent}
    {lr : Nat → Ent → Nat × Nat} (hj : j < 824) (hc : c ≤ HT3.Frames.capacity j)
    (same : ∀ p, p ≠ frameAt j 24 → m'.getMem p = m.getMem p) (h : Node m j es lr c) :
    Node m' j es lr c := by
  obtain ⟨L1, L2⟩ := big3 j hj
  have f24 := frame_nat hj (show 24 < 64 by decide)
  have f0 : m'.getMem (frameAt j 0) = m.getMem (frameAt j 0) :=
    same _ (frame_ne hj hj (by decide) (by decide) (Or.inr (by decide)))
  refine ⟨by rw [startOf, half, f0]; exact h.start, by rw [endOf, half, f0]; exact h.finish,
    h.bound, h.small, fun i hi => slot_congr (fun k hk => same _ ?_) (h.slots i hi)⟩
  intro e
  have := congrArg BitVec.toNat e
  have hb := h.bound
  rw [slot_nat (by omega) (by omega), f24] at this
  omega

theorem capAt_le {P : Nat} (hP : 2 ≤ P) : capAt P ≤ HT3.Frames.capacity P := by
  rw [capacity_eq hP]; exact le_rfl

theorem step_cur_eq {m m' : MachineState} {P : Nat}
    (h : m'.getMem (frameAt P 24) = m.getMem (frameAt P 24)) :
    stepOf m' P = stepOf m P ∧ curOf m' P = curOf m P :=
  ⟨by rw [stepOf, half, h]; rfl, by rw [curOf, half, h]; rfl⟩

theorem kept_visit {s t : MachineState} (k : TopSeek.Kept s t) : RegsPreserved visitRegs s t :=
  fun r hr => k.regs r (fun h => hr (List.mem_append_right _ h))

theorem scratch_visit {s t : MachineState} (k : RegsPreserved TopSeek.scratch s t) :
    RegsPreserved visitRegs s t :=
  fun r hr => k r (fun h => hr (List.mem_append_right _ h))

/-! ### The model -/

section
variable {j n : Nat} {le re X Y es : List Ent} {s : Nat} {q : List (Nat × Nat)}

theorem moreB_full (f : Nat) (h : n ≤ es.length) : moreB j n le re X Y f es s q = pure es := by
  cases f with
  | zero => rfl
  | succ f => simp only [moreB, if_pos h]

theorem moreB_done (f : Nat) (h : X.length + Y.length ≤ s) :
    moreB j n le re X Y f es s [] = pure es := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [moreB]
    split_ifs with h1 h2 <;> first | rfl | omega

theorem moreB_draw (f : Nat) (h1 : ¬ n ≤ es.length) (h2 : s < X.length + Y.length) :
    moreB j n le re X Y (f + 1) es s [] = moreB j n le re X Y f es (s + 1) (newP j X Y s) := by
  simp only [moreB, if_neg h1, if_pos h2]

theorem moreB_ask (f : Nat) (h1 : ¬ n ≤ es.length) (p : Nat × Nat) :
    moreB j n le re X Y (f + 1) es s (p :: q) =
      (askB j le re p >>= fun e => moreB j n le re X Y f (es ++ [e]) s q) := by
  simp only [moreB, if_neg h1]

end

theorem askB_eq (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    askB j le re p = askP j (.tip le) (.tip re) p := rfl

#print axioms moreB_full
#print axioms moreB_done
#print axioms moreB_draw
#print axioms moreB_ask

end Alias29.U2752.Top.Mem
