import SignLogCapWalkCursorMove2752
import SignLogCapWalkRow2752
import SignLogCapWalkFull2752

/-! CERT.8.2.DOWN. The idle row descends directly. Measured from reserve,
64 + 18 - 51 = 31 covers the 18 steps of descendPaid. The entire memory
is unchanged, so the cursor lemmas preserve the entry counter and depth.
Hypotheses beyond the cut and walk invariants: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket.Site.ChildInsert (Layout slotsF)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark}
  {fs : History Place} {i j r depth : Nat} {p : Place} {h : Height}
  {a : Account} {b : Budget}

private theorem down_parent (phys : Physical h q t₀ a u) (regs : TreeRegs u)
    (lo : 2 ≤ r) (hi : r < h.count) (step : Nat)
    (ctrl : TopSeek.word u (framePtr r) 24 = BitVec.ofNat 64 step)
    (small : step < 2^64) : Lazy.Parent u r step := by
  have w := (Heap.width h).2
  refine ⟨by omega, by omega, regs.root, regs.mode,
    (phys.store.placed.cells r (by omega) (by omega)).inner hi, ?_⟩
  rw [ctrl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- Edge rule for the `.down r depth step` cut (CERT.8.2.DOWN). -/
theorem edge_down {step : Nat}
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.down r depth step))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .down) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, allRows, pc, ptr, lo, inner, room, idle⟩ := cut
  have hi : r < 2*h.count := by omega
  have openRoom : Lazy.openAt u r := by
    right
    have win := phys.store.placed.window lo hi
    rw [BitVec.ult, win.endEq, win.limitEq, decide_eq_true_eq]
    unfold Layout.slot
    omega
  have stepLt : step < 2^64 := by
    have ccap := phys.valid.cap (supplier r step) (by unfold supplier; omega)
      (by unfold supplier; omega)
    have sl := (childLayout h).bound (supplier r step + 1) (by unfold supplier; omega)
    rw [(childLayout h).step (supplier r step) (by unfold supplier; omega)] at sl
    have dr := idle.len.draw
    have hf : slotsF H < 2^30 := by
      unfold H
      have := supported h
      rcases this with e | e | e <;> rw [e] <;> decide
    omega
  have par := down_parent phys regs lo inner step idle.ctrl.step stepLt
  obtain ⟨t', run', pc', node', keep'⟩ := par.descendPaid (l := l) (by omega) pc ptr openRoom idle.ctrl.cur
  have small : r < 128 := by
    have cap : h.count ≤ 64 := by cases h <;> decide
    omega
  have same : OneWord r u t' := fun _ _ => by unfold MachineState.getMem; rw [keep'.mem]
  have phys' := phys.cursor lo hi same phys.valid rfl
  have ret' := ret.cursor small same
  have regs' := regs.cursor small same
    (fun x hx => keep'.regs x (fun hmem => hx (List.mem_cons_of_mem _ hmem)))
  have stkT : Stack h a t' (supplier r step) (depth + 1 + 1) :=
    .push (stk.move (fun _ _ => by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) (fun _ _ => rfl))
      ⟨⟨by omega, inner⟩, idle.ctrl.move (by unfold MachineState.getMem; rw [keep'.mem]),
        idle.len, fun _ => ⟨idle.swept, room⟩⟩
  have rowsT : AllRows h a t' := fun x xlo xhi =>
    (allRows x xlo xhi).move (by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) rfl
  have dlt : depth + 1 < H := by
    have pw := stk.pow
    have hc : h.count = 2 ^ H := by unfold H; cases h <;> decide
    have : 2 ^ (depth + 1) < 2 ^ H := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  have usg : usage h a t' = usage h a u := same.sums small h a
  have pay := spend_plain ok (y := usage h a t') (r' := reserve H (depth + 1 + 1) .seek) (n := 18)
    (by rw [usg]) (by rw [usg]) (by rw [usg])
    (by rw [usg]; unfold phi reserve; omega)
  refine Edge.step .plain 18 _ pay (by simp [Ticket.fee, Budget.fuel])
    (.steps (o := 0) run' (.next (.inr ?_)))
  exact ⟨a, .seek (supplier r step) (depth + 1), phys', ret', regs',
    ⟨stkT, rowsT, pc', node'⟩, ok_least H _ _⟩

#print axioms edge_down
end Alias29.U2752.LogCap.OwnerWalk
