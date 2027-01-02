import SignOwnerOpening
import SignPackCodec

/-! Complete the owner return through either the opening guard rejection
or successful typed output. Only entry values occur in the hypotheses. -/
namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PackValue (inputs fields_valid)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 25000

variable {s t : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k}

/-- Packer entry after the two instructions already covered by Opening.run. -/
theorem PackCodec.entry (pc : s.pc = 0x621c) (ra : s.getReg .x1 = 0x74ac)
    (arg : s.getReg .x10 = BitVec.ofNat 64 k.val)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val) (eq : inputs s.mem = Wire.fields sig) :
    ∃ t c, c ≤ 80439 ∧ readBuffer t 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer t 80 2752) = some sig ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+80439) s) =
        ⟨.success, t, c, 0⟩ := by
  obtain ⟨u,d,c,steps,le,bound,save,done,temp,hold⟩ :=
    PackValid.body pc arg (fields_valid eq)
  obtain ⟨t,data,_,stop⟩ := PackTail.packed done temp (save.trans ra)
  have bytes := (PackValue.result k prof hold data).wire prof eq
  refine ⟨t,c+1024,by omega,bytes,by rw [bytes]; exact Wire.unpack_pack sig,?_⟩
  intro h fuel
  rw [show fuel+80439 = (fuel+(80439-d-1024)+1024)+d by omega,
    steps.execute,evalWithAnswerFn_map,stop]
  rfl

namespace Scan.OwnerCodec
open HT3 (word dst)
open OwnerPath (Height height top)
open Lower (Pairs)

structure Returned (l : Height) (r n : Nat) (p : Pairs) (s : MachineState) : Prop where
  pc : s.pc = OwnerPath.resume l
  ok : s.getReg .x10 = 1
  base : s.getReg .x2 = 0x18d0
  row : s.getMem 4368 = word r
  path : s.getMem 0x1908 = dst n
  size : n ≤ 32
  left : s.getReg .x17 = (p (top l)).1
  right : s.getReg .x18 = (p (top l)).2
  trail : OwnerPath.Trail l r p s
  table : OwnerPath.Table l s

variable {l : Height} {r n : Nat} {p : Pairs}

theorem Returned.opening (entry : Returned l r n p s) :
    ∃ t d c, Steps image s d c t ∧ d ≤ 670*height l+6 ∧ c ≤ 676*height l+6 ∧
      OwnerPath.Output l r n p s t :=
  OwnerPath.to_opening entry.pc entry.ok entry.base entry.row entry.path entry.size
    entry.left entry.right entry.trail entry.table

/-- No record or digit preconditions are needed after a cursor mismatch.
The failed run retains every owner path store already executed. -/
theorem mismatch (entry : Returned l r n p s) (wrong : n + height l ≠ 36) :
    ∃ t c, c ≤ 676*height l+13 ∧
      (∃ u, OwnerPath.Output l r n p s u ∧ t.mem = u.mem) ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height l+13)) s) =
          ⟨.failure,t,c,0⟩ := by
  obtain ⟨u,d,c,steps,le,bound,out⟩ := entry.opening
  obtain ⟨v,more,pc,mem⟩ := Reveal.Opening.mismatch out.pc (fun e =>
    wrong ((out.matches entry.size).mp e))
  refine ⟨halt v,c+4+3,by omega,⟨u,out,show v.mem = u.mem from funext mem⟩,?_⟩
  intro h fuel
  rw [show fuel+(676*height l+13) = (fuel+(676*height l+6-d)+3)+(d+4) by omega,
    (steps.trans more).execute,evalWithAnswerFn_map,failure pc]
  rfl

/-- The wire equality is a statement about the entry data and the
quotient, sibling, nonce and mark values computed from those same data. -/
theorem run (entry : Returned l r n p s) (count : n + height l = 36)
    (ready : Reveal.Opening.Ready (tip r p s))
    (prof : s.getMem 0x1900 = word k.val) (typed : fields l r p s = Wire.fields sig) :
    ∃ t c, c ≤ 676*height l+80889 ∧ readBuffer t 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer t 80 2752) = some sig ∧
      ∀ (h : Hash) (fuel : Nat),
        evalWithAnswerFn h (Riscv.execute image (fuel+(676*height l+80889)) s) =
          ⟨.success,t,c,0⟩ := by
  obtain ⟨u,d,c,steps,le,bound,out⟩ := entry.opening
  obtain ⟨v,more,call,values,profile,arg⟩ := assembled out count ready
  obtain ⟨t,c',bound',bytes,decode,stop⟩ := PackCodec.entry call.pc call.ra
    (arg.trans prof) (profile.trans prof) (values.trans typed)
  refine ⟨_,c+444+c',by omega,bytes,decode,?_⟩
  intro h fuel
  rw [show fuel+(676*height l+80889) = (fuel+(676*height l+69-d)+80439)+(d+381) by omega,
    (steps.trans more).execute,evalWithAnswerFn_map,stop]
  rfl

/-- Even if the profile or field values are invalid, the entire suffix
obeys this cycle bound and performs no HASH at any fuel level. -/
theorem terminal (entry : Returned l r n p s)
    (ready : n + height l = 36 → Reveal.Opening.Ready (tip r p s)) (h : Hash) :
    FixedSegment image h (fun _ => False) s 0 (676*height l+80889) := by
  obtain ⟨u,d,c,steps,le,bound,out⟩ := entry.opening
  by_cases count : n + height l = 36
  · obtain ⟨v,more,call,_⟩ := assembled out count (ready count)
    obtain ⟨t,_,_,body,_,cap,save,e⟩ := PackRun.body call.pc
    have site : (t.pc = 0x68b4 ∧ t.getReg .x5 = 0x72000) ∨ t.pc = 0x68dc := by
      rcases e with fail | ⟨done,_,_,_,_,temp,_⟩
      · exact .inr fail
      · exact .inl ⟨done,temp⟩
    exact (FixedSegment.steps ((steps.trans more).trans body)
      (PackTail.terminal (save.trans call.ra) site h)).weaken le_rfl (by omega)
  · obtain ⟨v,more,pc,_⟩ := Reveal.Opening.mismatch out.pc (fun e =>
      count ((out.matches entry.size).mp e))
    exact (FixedSegment.steps (steps.trans more) (reject (h := h) pc)).weaken le_rfl (by omega)

end Scan.OwnerCodec
end Alias29.U2752.Signer
