import Alias29CallBlocks
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 70000
set_option maxRecDepth 3000

theorem saveWords {s t : MachineState} {a : BitVec 256}
    (hm : t.mem = s.mem) (hs : Check.Words s a) : Check.Words t a := by
  unfold Check.Words MachineState.getMem at *
  rw [hm]; exact hs
theorem saveAt {s t : MachineState} {x : List Byte} {b : Nat}
    (hm : t.mem = s.mem) (hs : At s b x) : At t b x := by
  intro i hi
  rw [←hs i hi]
  unfold MachineState.getByte MachineState.getMem
  rw [hm]
theorem x8 {s t : MachineState} (hr : Fields.Returned s t) : t.getReg .x8 = s.getReg .x8 :=
  congrArg (fun r => r.2.2.2.2.1) hr.2

def Success (s t : MachineState) (x : Accepted) :=
  t.pc = 4212#64 ∧ t.getReg .x8 = BitVec.ofNat 64 (layout x).2.2.2.2.1.val ∧
  t.mem = Fields.physical s.mem x ∧ Fields.Preserve s t
def Reject (im : Image) (s t : MachineState) :=
  fetch im t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 ∧ t.mem = s.mem

theorem verify {s : MachineState} {a : BitVec 256}
    (hp : s.pc = 4196#64) (h : Check.Words s a) (ha : At s 16760832 alphabet) (hr : At s 16775792 ro) :
    ∃ k c t, Steps Verify.image s k c t ∧ k ≤ c ∧
      ((∃ g : good (limbs (answer a)), Success s t ⟨answer a,g⟩ ∧ c ≤ 520) ∨
        (¬good (limbs (answer a)) ∧ Reject Verify.image s t ∧ c ≤ 123)) := by
  have h0 := run0 s hp True.intro
  obtain ⟨k,c,u,g,hk,hc,hm,_,hu,out⟩ :=
    Check.verify (s:=st0 s) (a:=a) rfl (saveAt rfl hr) (saveWords rfl h)
  have h1 := run1 u (hu.trans (by change 4200#64 &&& ~~~1#64 = _;decide)) True.intro
  have pc : (st1 u).pc = if u.getReg .x10 == 0#64 then 4484#64 else 4204#64 := rfl
  have f := (h0.trans g).trans h1
  by_cases ok : good (limbs (answer a))
  · have hi := Fields.ofCheck ok out
    rw [Check.expected,dif_pos ok] at out
    have o : u.getReg .x10 = 1#64 := out.1
    rw [o] at pc
    have h2 := run2 (st1 u) pc True.intro
    let v := st2 (st1 u)
    have mem : v.mem = s.mem := hm
    obtain ⟨t,ht,hret,hpres,hmem⟩ :=
      Fields.run (s:=v) Sections.verify_CODE_decode_hmsg_fields_at rfl (saveWords mem h)
        ok hi (saveAt mem ha) (saveAt mem hr)
    have h8 : v.getReg .x8 = BitVec.ofNat 64 (layout ⟨answer a,ok⟩).2.2.2.2.1.val := out.2.1
    have pres : Fields.Preserve s v := fun b _ => congrFun mem b
    exact ⟨_,_,_,(f.trans h2).trans ht,by omega,Or.inl ⟨ok,⟨hret.1.trans (by change 4212#64 &&& ~~~1#64 = _;decide),(x8 hret).trans h8,
      hmem.trans (congrArg (fun m => Fields.physical m _) mem),pres.trans hpres⟩, by omega⟩⟩
  · rw [Check.expected,dif_neg ok] at out
    have o : u.getReg .x10 = 0#64 := out
    rw [o] at pc
    have h3 := run3 (st1 u) pc True.intro
    exact ⟨_,_,_,f.trans h3,by omega,Or.inr ⟨ok,⟨call3 _,rfl,rfl,hm⟩,by omega⟩⟩
#print axioms verify
end Alias29.Images.Caller
