import SignHT3Divide

/-! The HT3 leaf sibling supplies the next target. Divide by 55,304,
copy the selected nonce, and launch HT2 with the tree index. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (divmod128_64_spec)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 950000

abbrev carry.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1c50#64), r12 := (.c 0xd808#64) }, [], []⟩, (.c 0x151c#64), .jump, 3, 3⟩
theorem carry : (symRun {} (part 63 3) 0x1c44 3) = some carry.res := by rfl
abbrev store.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x70d68#64) }, [(⟨(some (.reg .x2)), 32#64⟩, (.reg .x12)), (⟨none, 0x70d70#64⟩, (.reg .x11)), (⟨none, 0x70d68#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.c 0x1c64#64), .fuel, 5, 5⟩
theorem store : (symRun {} (part 66 5) 0x1c50 5) = some store.res := by rfl
abbrev nonce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.un (.ld .wu 0) (.ld (.bin .add (.reg .x17) (.c 16#64)))) }, [], [.align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 16#64⟩ 4]⟩, (.c 0x1c68#64), .fuel, 1, 1⟩
theorem nonce : (symRun {} (part 71 1) 0x1c64 1) = some nonce.res := by rfl
abbrev finish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x70cd8#64) }, [(⟨(some (.reg .x2)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x2)), 56#64⟩, (.reg .x22)), (⟨none, 0x70cd8#64⟩, (.reg .x7))], [.valid ⟨(some (.reg .x2)), 40#64⟩ 8, .valid ⟨(some (.reg .x2)), 56#64⟩ 8]⟩, (.c 0x1c7c#64), .fuel, 5, 5⟩
theorem finish : (symRun {} (part 72 5) 0x1c68 5) = some finish.res := by rfl
abbrev invoke.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1c88#64), r11 := (.bin .srl (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))) (.c 28#64)) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8]⟩, (.c 0x4d18#64), .jump, 3, 3⟩
theorem invoke : (symRun {} (part 77 3) 0x1c7c 3) = some invoke.res := by rfl

variable {s t : MachineState} {r : Nat} {m d : Word}

def label (s : MachineState) (r : Nat) :=
  let p := ptr (sibling r 0)
  value (s.getMem p) (s.getMem (p+8))

def nonceValue (s : MachineState) (r : Nat) :=
  (extractWord32 (s.getMem (ptr (leaf r)+16)) 0).zeroExtend 64

structure Carry (s t : MachineState) (r : Nat) : Prop where
  lo : t.getMem 0x70d68 = low (label s r / 55304)
  hi : t.getMem 0x70d70 = high (label s r / 55304)
  target : t.getMem 0x18f0 = word (label s r % 55304)
  frame : ∀ x, x ∉ [0x70d68,0x70d70,0x18f0] → t.getMem x = s.getMem x

private theorem save {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1c50) (base : s.getReg .x2 = 0x18d0)
    (lo : s.getReg .x10 = low (label s r / 55304))
    (hi : s.getReg .x11 = high (label s r / 55304))
    (target : s.getReg .x12 = word (label s r % 55304)) :
    Steps im s 5 5 (store.res.toState s) ∧ Carry s (store.res.toState s) r := by
  have c : CodeAt im 0x1c50 (part 66 5) := CodeAt.sub block 66 5 (by decide)
  refine ⟨symRun_sound store c s pc ?_,?_,?_,?_,?_⟩
  · simp only [Result.obligs, store.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · simp only [Result.toState_getMem, store.res, memEval, Addr.eval, E.eval, base]
    exact lo
  · simp only [Result.toState_getMem, store.res, memEval, Addr.eval, E.eval, base]
    exact hi
  · simp only [Result.toState_getMem, store.res, memEval, Addr.eval, E.eval, base]
    exact target
  · intro x hx
    apply Result.toState_getMem_frame
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)

private theorem do_carry {im : Image} (prog : WalkCode im)
    (cur : Loaded r 0 m d s) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 656 ∧ c ≤ 662 ∧ t.pc = 0x1c64 ∧
      t.getReg .x2 = 0x18d0 ∧ t.getReg .x17 = ptr (leaf r) ∧ t.getReg .x22 = d ∧
      Carry s t r := by
  have code : CodeAt im 0x1c44 (part 63 3) := CodeAt.sub prog.walk 63 3 (by decide)
  have go := symRun_sound carry code s (cur.pc.trans (if_pos rfl)) True.intro
  let v := carry.res.toState s
  obtain ⟨u,n,c,nc,cc,run,ret,x,y,z,keep,mem⟩ := divmod128_64_spec prog.div v rfl
    _ _ 55304 (by decide) (by decide) cur.lo cur.hi rfl
  have pc : u.pc = 0x1c50 := ret.trans (by rw [show v.getReg .x1 = 0x1c50 from rfl]; decide)
  have base := (keep .x2 (by decide)).trans cur.base
  have child := (keep .x17 (by decide)).trans cur.child
  have dest := (keep .x22 (by decide)).trans cur.dest
  have eq : label u r = label s r := by unfold label; dsimp only; rw [mem,mem]; rfl
  have lo : u.getReg .x10 = low (label u r / 55304) := by rw [eq]; exact x
  have hi : u.getReg .x11 = high (label u r / 55304) := by rw [eq]; exact y
  have target : u.getReg .x12 = word (label u r % 55304) := by rw [eq]; exact z
  obtain ⟨put,out⟩ := save prog.walk pc base lo hi target
  refine ⟨_,3+n+5,3+c+5,(go.trans run).trans put,by omega,by omega,rfl,base,?_,dest,?_,
    ?_,?_,fun x hx => (out.frame x hx).trans (mem x)⟩
  · simp only [node,pow_zero,Nat.div_one] at child
    exact child
  · rw [← eq]; exact out.lo
  · rw [← eq]; exact out.hi
  · rw [← eq]; exact out.target

private theorem read_nonce {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1c64) (hr : r < 412)
    (addr : s.getReg .x17 = ptr (leaf r)) :
    Steps im s 1 1 (nonce.res.toState s) ∧
      (nonce.res.toState s).getReg .x7 = nonceValue s r := by
  have code : CodeAt im 0x1c64 (part 71 1) := CodeAt.sub block 71 1 (by decide)
  refine ⟨symRun_sound nonce code s pc ?_, ?_⟩
  · have := leaf_bounds hr
    simp only [Result.obligs, nonce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, addr,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES,
      ptr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · change (extractWord32 (s.getMem (s.getReg .x17 + 16)) 0).zeroExtend 64 = _
    rw [addr]; rfl

structure Launch (d : Word) (s t : MachineState) : Prop where
  pc : t.pc = 0x4d18
  link : t.getReg .x1 = 0x1c88
  base : t.getReg .x2 = 0x18d0
  index : t.getReg .x11 = s.getMem 4320 >>> (28 : Nat)
  leafNonce : t.getMem 0x70cd8 = s.getReg .x7
  path : t.getMem 0x1908 = d
  pad : t.getMem 0x18f8 = 0
  frame : ∀ x, x ∉ [0x70cd8,0x1908,0x18f8] → t.getMem x = s.getMem x

private theorem launch {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1c68) (base : s.getReg .x2 = 0x18d0)
    (dest : s.getReg .x22 = d) : ∃ t, Steps im s 8 8 t ∧ Launch d s t := by
  have a : CodeAt im 0x1c68 (part 72 5) := CodeAt.sub block 72 5 (by decide)
  have b : CodeAt im 0x1c7c (part 77 3) := CodeAt.sub block 77 3 (by decide)
  have go := symRun_sound finish a s pc (by
    simp only [Result.obligs, finish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]; decide)
  let u := finish.res.toState s
  have ub : u.getReg .x2 = 0x18d0 := base
  have run := symRun_sound invoke b u rfl (by
    simp only [Result.obligs, invoke.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ub]; decide)
  have frame (x : Word) (hx : x ∉ [0x70cd8,0x1908,0x18f8]) : u.getMem x = s.getMem x := by
    apply Result.toState_getMem_frame
    simp only [finish.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,base] <;>
      rintro rfl <;> exact absurd hx (by decide)
  refine ⟨_,go.trans run,rfl,rfl,ub,?_,?_,?_,?_,frame⟩
  · change u.getMem (u.getReg .x2 + 0xfffffffffffff810#64) >>> (28 : Nat) = _
    rw [ub, show (0x18d0 : Word) + 0xfffffffffffff810#64 = 4320 from rfl, frame _ (by decide)]
  · change (finish.res.toState s).getMem 0x70cd8 = _
    simp only [Result.toState_getMem, finish.res, memEval, Addr.eval, E.eval, base]
    rfl
  · change (finish.res.toState s).getMem 0x1908 = _
    simp only [Result.toState_getMem, finish.res, memEval, Addr.eval, E.eval, base]
    exact dest
  · change (finish.res.toState s).getMem 0x18f8 = _
    simp only [Result.toState_getMem, finish.res, memEval, Addr.eval, E.eval, base]
    rfl

/-- HT2 entry, including the target carried from the leaf sibling
and the low nonce word read from the chosen leaf. -/
structure Enter (r : Nat) (d : Word) (s t : MachineState) : Prop where
  pc : t.pc = 0x4d18
  link : t.getReg .x1 = 0x1c88
  base : t.getReg .x2 = 0x18d0
  index : t.getReg .x11 = s.getMem 4320 >>> (28 : Nat)
  lo : t.getMem 0x70d68 = low (label s r / 55304)
  hi : t.getMem 0x70d70 = high (label s r / 55304)
  target : t.getMem 0x18f0 = word (label s r % 55304)
  leafNonce : t.getMem 0x70cd8 = nonceValue s r
  path : t.getMem 0x1908 = d
  pad : t.getMem 0x18f8 = 0
  frame : ∀ x, x ∉ [0x70d68,0x70d70,0x18f0,0x70cd8,0x1908,0x18f8] → t.getMem x = s.getMem x

theorem Loaded.finish_of_code {im : Image} (prog : WalkCode im)
    (cur : Loaded r 0 m d s) (hr : r < 412) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 665 ∧ c ≤ 671 ∧ Enter r d s t := by
  obtain ⟨u,n,c,go,cap,cc,pc,base,addr,dest,out⟩ := do_carry prog cur
  obtain ⟨step,read⟩ := read_nonce prog.walk pc hr addr
  obtain ⟨t,call,res⟩ := launch prog.walk (s := nonce.res.toState u) rfl base dest
  have nv : nonceValue u r = nonceValue s r := by
    have size : (ptr (leaf r)+16).toNat < 0x58000 ∧ 0x50000 ≤ (ptr (leaf r)+16).toNat := by
      have := leaf_bounds hr
      rw [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,show (16 : Word).toNat = 16 from rfl]
      omega
    unfold nonceValue
    rw [out.frame _ ?_]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e) <;> rw [e] at size <;> exact absurd size (by decide)
  refine ⟨_,n+1+8,c+1+8,(go.trans step).trans call,by omega,by omega,res.pc,res.link,res.base,?_,
    (res.frame _ (by decide)).trans out.lo,(res.frame _ (by decide)).trans out.hi,
    (res.frame _ (by decide)).trans out.target,res.leafNonce.trans (read.trans nv),res.path,res.pad,?_⟩
  · exact res.index.trans (congrArg (fun x : Word => x >>> (28 : Nat)) (out.frame 4320 (by decide)))
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    exact (res.frame _ (by simpa using hx.2.2.2)).trans
      (out.frame _ (by simpa using And.intro hx.1 (And.intro hx.2.1 hx.2.2.1)))

theorem Loaded.finish (cur : Loaded r 0 m d s) (hr : r < 412) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 665 ∧ c ≤ 671 ∧ Enter r d s t :=
  Loaded.finish_of_code walkCode cur hr

#print axioms Loaded.finish
end Alias29.U2752.Signer.Scan.HT3
