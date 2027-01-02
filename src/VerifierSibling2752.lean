import VerifierSiblingPaths

/-! Sibling decoding at all four sites of the 2,752-byte verifier.
The same code serves both repeating climbs and both handoffs. -/
namespace Alias29.U2752.Verifier.Sibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {k : Fin 4} {i : Fin 36} {m q : ℕ}

/-- Combine.Done.path_field uses the flattened wire index. -/
theorem field_value (sig : Wire.Sig2752 k) (i : Fin 36) :
    (Wire.fields sig).getD (144 + i.val) 0 = (sig.path i).val := by
  have eq : (Wire.fields sig).drop 144 = List.ofFn (fun j => (sig.path j).val) := by
    simp only [Wire.fields, List.drop_succ_cons, List.drop_append, List.length_ofFn,
      Nat.reduceSub, List.drop_zero]
    rw [List.drop_of_length_le (by simp), List.drop_of_length_le (by simp),
      List.drop_of_length_le (by simp), List.nil_append, List.nil_append, List.nil_append]
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, eq,
    List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

/-- Read an unpacked path record whose field and modulus have been
preserved since the combine block wrote the slot. -/
theorem Entry.of_record (sig : Wire.Sig2752 k)
    (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val)
    (field : Combine.record s (Combine.slot 0x5000 i.val) =
      (Wire.fields sig).getD (144 + i.val) 0)
    (modulus : (s.getMem (Combine.slot 0x5000 i.val + 24)).toNat = pathMod k i) :
    Entry s k i (sig.path i).val := by
  refine ⟨ptr, ?_, ?_, (sig.path i).isLt⟩
  · rw [ptr, field, field_value]
  · rw [ptr, modulus]

theorem Frame.cursor (f : Frame s t) (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val) :
    t.getReg .x24 = Combine.slot 0x5000 (i.val + 1) := by
  rw [f.next, ptr, Combine.slot, Combine.slot, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add _ 32]
  rfl

theorem Done.order (d : Done s t m q) (atSite : Site s.pc) :
    CodeAt image t.pc orderPair := by
  rw [d.pc]
  generalize s.pc = pc at atSite ⊢
  rcases atSite with rfl | rfl | rfl | rfl
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

theorem Entry.result_lt (e : Entry s k i q) (ok : Good (pathMod k i) q (current s))
    (d : Done s t (pathMod k i) q) : value t < 131 * 2^120 := by
  rw [d.result, recover]
  split
  · rename_i mask
    exact e.short_fit mask
  · rename_i split
    have b := ok.resolve_left split
    unfold body at b
    omega

/-- Decode one record and resume with the remaining fuel. All memory
and every register outside scratch are preserved. -/
theorem Entry.advance (e : Entry s k i q) (atSite : Site s.pc)
    (ok : Good (pathMod k i) q (current s)) :
    let m := pathMod k i
    ∃ t, Done s t m q ∧ value t < 131 * 2^120 ∧ CodeAt image t.pc orderPair ∧
      Steps image s (count m) (cycles m) t ∧
      ∀ fuel, Riscv.execute image (fuel + count m) s =
        (fun r : Execution => r.charge (cycles m) 0) <$> Riscv.execute image fuel t := by
  obtain ⟨t, steps, d⟩ := e.run atSite.code ok
  exact ⟨t, d, e.result_lt ok d, d.order atSite, steps, steps.execute⟩

theorem Entry.halt (e : Entry s k i q) (atSite : Site s.pc)
    (bad : ¬ Good (pathMod k i) q (current s)) :
    ∃ t, Rejected image s t ∧
      ∀ fuel, Riscv.execute image (fuel + 46) s = pure ⟨.failure, t, 91, 0⟩ := by
  obtain ⟨t, r⟩ := e.reject atSite.code bad
  exact ⟨t, r, r.execute⟩

/-- The wire field of a matched sibling always passes the test.
Both limbs are restored, including the high digit. -/
theorem roundtrip (k : Fin 4) (i : Fin 36) (y : Node) (bound : y.toNat < 131 * 2^120)
    (atSite : Site s.pc) (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val)
    (field : Combine.record s (s.getReg .x24) = (Wire.pathField k i y.toNat bound).val)
    (modulus : (s.getMem (s.getReg .x24 + 24)).toNat = pathMod k i)
    (label : current s % 2^120 % pathMod k i = y.toNat % 2^120 % pathMod k i) :
    let m := pathMod k i
    ∃ t, Steps image s (count m) (cycles m) t ∧ Frame s t ∧ CodeAt image t.pc orderPair ∧
      t.getReg .x6 = nodeLo0 y ∧ t.getReg .x7 = nodeLo1 y := by
  have e : Entry s k i (Wire.pathField k i y.toNat bound).val :=
    ⟨ptr, field, modulus, (Wire.pathField k i y.toNat bound).isLt⟩
  obtain ⟨t, steps, d⟩ := e.run atSite.code (matched k i bound label)
  have v := d.result.trans (Wire.recover_pathField k i bound label)
  have f := Last.limbs _ _ _ v
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at f
  exact ⟨t, steps, d.toFrame, d.order atSite, f⟩

/-- Include a failed check and every fuel cutoff in the same
zero-block budget. The next block begins at orderPair. -/
theorem Entry.segment (e : Entry s k i q) (atSite : Site s.pc) :
    Segment image (fun t => Done s t (pathMod k i) q) s 0 (cycles (pathMod k i)) := by
  by_cases ok : Good (pathMod k i) q (current s)
  · obtain ⟨_, steps, d⟩ := e.run atSite.code ok
    exact .steps steps (.next d)
  · obtain ⟨_, r⟩ := e.reject atSite.code ok
    rw [cycles, if_neg (fun mask => ok (.inl mask))]
    exact .steps r.steps (.stop r.halt (by rw [r.mode]; rfl))

/-- The low-part bound matters even when the arithmetic recovery
function would give a value below the full node radix. -/
theorem split_cutoff :
    let m := pathMod 0 16
    let q := m * (2^120 / m)
    let x := 2^120 % m
    m = 131 ∧ q < 2^104 * pathRadix m ∧ body m q x = 2^120 ∧
      ¬ Good m q x ∧ recover m q x < 131 * 2^120 := by
  dsimp only [Good]
  decide +kernel

end Alias29.U2752.Verifier.Sibling
