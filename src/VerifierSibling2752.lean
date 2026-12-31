import VerifierSiblingPaths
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
theorem Entry.of_record (sig : Wire.Sig2752 k)
  (ptr : s.getReg .x24 = Combine.slot 0x5000 i.val)
  (field : Combine.record s (Combine.slot 0x5000 i.val) =
    (Wire.fields sig).getD (144 + i.val) 0)
  (modulus : (s.getMem (Combine.slot 0x5000 i.val + 24)).toNat = pathMod k i) :
  Entry s k i (sig.path i).val := by
 refine ⟨ptr, ?_, ?_, (sig.path i).isLt⟩
 · rw [ptr, field, field_value]
 · rw [ptr, modulus]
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
theorem Entry.advance (e : Entry s k i q) (atSite : Site s.pc)
  (ok : Good (pathMod k i) q (current s)) :
  let m := pathMod k i
  ∃ t, Done s t m q ∧ value t < 131 * 2^120 ∧ CodeAt image t.pc orderPair ∧
    Steps image s (count m) (cycles m) t ∧
    ∀ fuel, Riscv.execute image (fuel + count m) s =
      (fun r : Execution => r.charge (cycles m) 0) <$> Riscv.execute image fuel t := by
 obtain ⟨t, steps, d⟩ := e.run atSite.code ok
 exact ⟨t, d, e.result_lt ok d, d.order atSite, steps, steps.execute⟩
theorem Entry.segment (e : Entry s k i q) (atSite : Site s.pc) :
  Segment image (fun t => Done s t (pathMod k i) q) s 0 (cycles (pathMod k i)) := by
 by_cases ok : Good (pathMod k i) q (current s)
 · obtain ⟨_, steps, d⟩ := e.run atSite.code ok
   exact .steps steps (.next d)
 · obtain ⟨_, r⟩ := e.reject atSite.code ok
   rw [cycles, if_neg (fun mask => ok (.inl mask))]
   exact .steps r.steps (.stop r.halt (by rw [r.mode]; rfl))
#print axioms field_value
#print axioms Entry.of_record
#print axioms Done.order
#print axioms Entry.result_lt
#print axioms Entry.advance
#print axioms Entry.segment
end Alias29.U2752.Verifier.Sibling
