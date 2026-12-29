import Top2752RootLayout

/-!
# The recovery search returns the selected root pair

`steps` runs the keygen image from the root combine to offer or miss with
the actual list lengths. On a hit, both selected records fit and yield the
low 128 bits of the corresponding `pickH` values. On a miss, `rootPick`
is empty. `run` packages the zero-block simulation of the pure return
after `batchDown`, with the uniform allowance from the two capacities.
-/

namespace Alias29.U2752.Top.Mem.RootSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {s t : MachineState} {H : Heap} {lx ly lr : Nat → Ent → Nat × Nat}
  {cx cy c j : Nat} {es : List Ent} {U : List Nat}

private theorem selected (hj : j = 2 ∨ j = 3) (kid : Kid s j es lr c U)
    (mem : t.mem = s.mem) {r : Reg} {i : Nat} (hi : i < U.length)
    (ptr : t.getReg r = slotAt j (U.getD i 0)) :
    TopCall.Fits (t.getReg r) ∧ TopCall.node t r = (atE es (U.getD i 0)).setWidth 128 := by
  obtain ⟨-, ok, -, room, top⟩ := kid_row (P := 1) (by decide) hj kid i hi
  rw [List.getD_eq_getElem _ _ hi] at ptr ⊢
  constructor
  · have al := (out_facts j (by omega)).1
    have num : (slotAt j U[i]).toNat = ptrP j U[i] :=
      TopBatch.small (n := ptrP j U[i]) (by omega)
    apply TopCall.fits_of_bounds
    · rw [ptr, num, ptrP]
      omega
    · rw [ptr, num]
      unfold MEMORY_BYTES
      omega
  · rw [atE, List.getD_eq_getElem _ _ ok]
    exact node_slot ptr (slot_congr (fun _ _ => getMem_of_mem mem _) (kid.node.slots _ ok))

theorem steps (pc : s.pc = TopCombine.loc 0x1148 318) (frame : s.getReg .x4 = addr 1)
    (saved : TopCall.Saved s 0x1020) {T : Leaves} (env : Env s T 1)
    (kl : Kid s 2 (H 2).es lx cx (H 2).use) (kr : Kid s 3 (H 3).es ly cy (H 3).use) :
    ∃ t k, Steps Keygen.Image2752.image s k k t ∧
      k ≤ (8 * (H 3).use.length + 6) * (H 2).use.length + 6 ∧
      TopCall.Terminal 0x1148 t ((rootPick H).map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved t 0x1020 := by
  have lay := layout (H := H) frame (env.statics 1 le_rfl le_rfl (by decide)) kl kr
  obtain ⟨t, k, path, bound, kept, mode, result⟩ := TopBatch.combine_root TopBatch.keygen_batch
    (pc.trans (TopBatch.combinePC _).symm) (frame.trans env.root.symm) lay.children
  refine ⟨t, k, path, bound, ?_, (kept.regs .x3 (by decide)).trans saved.ctrl,
    (getMem_of_mem kept.mem _).trans saved.link⟩
  rcases result with ⟨miss, -, stop⟩ | ⟨i, j, pair, -, stop⟩
  · rw [(rootPick_none_iff lay.aligned).mpr miss]
    exact stop
  · have hi := pair.first.left
    have hj := pair.first.right
    obtain ⟨left, l⟩ := selected (.inl rfl) kl kept.mem hi (pair.left.trans (lay.left i hi))
    obtain ⟨right, r⟩ := selected (.inr rfl) kr kept.mem hj (pair.right.trans (lay.right j hj))
    rw [rootPick, first_head lay.aligned pair.first]
    change TopCall.Terminal 0x1148 t (some
      ((pickH H 9 2 ((H 2).use.getD i 0)).val.setWidth 128,
       (pickH H 9 3 ((H 3).use.getD j 0)).val.setWidth 128))
    rw [TopCall.Terminal]
    refine ⟨stop, fun retry => ?_, left, right, ?_⟩
    · exact absurd (mode.symm.trans retry.1) (by decide)
    · rw [TopCall.pair, l, r, pickH_val, pickH_val]

theorem run (pc : s.pc = TopCombine.loc 0x1148 318) (frame : s.getReg .x4 = addr 1)
    (saved : TopCall.Saved s 0x1020) {T : Leaves} (env : Env s T 1)
    (kl : Kid s 2 (H 2).es lx cx (H 2).use) (kr : Kid s 3 (H 3).es ly cy (H 3).use) :
    SimRun Keygen.Image2752.image s (pure (rootPick H)) 412807016 (fun t o cost =>
      Fair cost ∧ cost.blocks = 0 ∧ cost.cycles = cost.steps ∧
      TopCall.Terminal 0x1148 t (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved t 0x1020) := by
  obtain ⟨t, k, path, bound, stop, sv⟩ := steps (H := H) pc frame saved env kl kr
  have cap : (8 * HT3.Frames.capacity 3 + 6) * HT3.Frames.capacity 2 + 6 = 412807016 := by
    decide +kernel
  refine (SimRun.of_steps_val _ path).conseq ?_ ?_
  · rw [← cap]
    exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 kr.size) 6) kl.size) 6)
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩ -
    exact ⟨fair_steps path, rfl, rfl, stop, sv⟩

#print axioms steps
#print axioms run

end Alias29.U2752.Top.Mem.RootSearch
