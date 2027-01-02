import LowerLeafConversion

/-! Load the selected-leaf index, evaluate the polynomial at each
chain's point and assemble the layer-specific chain packet. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Signer.Scan.Attached (Layer)
open LeafPoly (acc coeff evalPoint chainRegs)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

def plain : Layer → Nat | .ht1 => 13 | _ => 12
def chains (l : Layer) := plain l + 9
def width : Layer → Nat | .ht1 => 43 | _ => 54
def chosen (l : Layer) := BitVec.ofNat 64 (0x10e8 + 8*layer l)
def markAddr (l : Layer) (i : Nat) := BitVec.ofNat 64 (0x800000 + 0x10000*layer l + 24*i)
def chainPC (l : Layer) := (site l).chain
def markPC (l : Layer) := chainPC l + 104
def word (l : Layer) (s : MachineState) :=
  ((s.getReg .x4 <<< (16 : Nat)) ||| BitVec.ofNat 64 (4096*layer l)) ||| (s.getReg .x9 <<< (28 : Nat))

private def load : Layer → BitVec 32
  | .ht0 => 0x81813303 | .ht1 => 0x82013303 | .ht2 => 0x82813303
private def marks : Layer → BitVec 32
  | .ht0 => 0x00800c37 | .ht1 => 0x00810c37 | .ht2 => 0x00820c37
private def tag : Layer → BitVec 32
  | .ht0 => 0x00000a13 | .ht1 => 0x00001a37 | .ht2 => 0x00002a37
private def stop : Layer → BitVec 32 | .ht1 => 0x02a00b93 | _ => 0x03500b93

def leafCode (l : Layer) := [load l,0x40430333,marks l,0x00000493,0x00006e37]
def packetCode (l : Layer) := [0x01021f13,tag l,0x014f6f33,0x01c49a13,0x014f6f33,0x00000e93,
  stop l,0x02053023,0x02053423,0x02053823,0x02053c23]

theorem leaf_at (l : Layer) : CodeAt Signer.image (leafPC l) (leafCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem packet_at (l : Layer) : CodeAt Signer.image (chainPC l + 60) (packetCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev leaf0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff818#64))) (.reg .x4)), r9 := (.c 0#64), r24 := (.c 0x800000#64), r28 := (.c 0x6000#64) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff818#64⟩ 8]⟩, (.c 0x3f10#64), .fuel, 5, 5⟩
theorem leaf0 : (symRun {} (leafCode .ht0) 0x3efc 5) = some leaf0.res := by rfl
abbrev leaf1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff820#64))) (.reg .x4)), r9 := (.c 0#64), r24 := (.c 0x810000#64), r28 := (.c 0x6000#64) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff820#64⟩ 8]⟩, (.c 0x4a28#64), .fuel, 5, 5⟩
theorem leaf1 : (symRun {} (leafCode .ht1) 0x4a14 5) = some leaf1.res := by rfl
abbrev leaf2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff828#64))) (.reg .x4)), r9 := (.c 0#64), r24 := (.c 0x820000#64), r28 := (.c 0x6000#64) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff828#64⟩ 8]⟩, (.c 0x552c#64), .fuel, 5, 5⟩
theorem leaf2 : (symRun {} (leafCode .ht2) 0x5518 5) = some leaf2.res := by rfl
abbrev pkt0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 28#64))
  ⟨⟨{ RegFile.init with r20 := e0, r23 := (.c 53#64), r29 := (.c 0#64), r30 := (.bin .or (.bin .or (.bin .sll (.reg .x4) (.c 16#64)) (.c 0#64)) e0) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8]⟩, (.c 0x3f78#64), .fuel, 11, 11⟩
theorem pkt0 : (symRun {} (packetCode .ht0) 0x3f4c 11) = some pkt0.res := by rfl
abbrev pkt1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 28#64))
  ⟨⟨{ RegFile.init with r20 := e0, r23 := (.c 42#64), r29 := (.c 0#64), r30 := (.bin .or (.bin .or (.bin .sll (.reg .x4) (.c 16#64)) (.c 0x1000#64)) e0) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8]⟩, (.c 0x4a90#64), .fuel, 11, 11⟩
theorem pkt1 : (symRun {} (packetCode .ht1) 0x4a64 11) = some pkt1.res := by rfl
abbrev pkt2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 28#64))
  ⟨⟨{ RegFile.init with r20 := e0, r23 := (.c 53#64), r29 := (.c 0#64), r30 := (.bin .or (.bin .or (.bin .sll (.reg .x4) (.c 16#64)) (.c 0x2000#64)) e0) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8]⟩, (.c 0x5594#64), .fuel, 11, 11⟩
theorem pkt2 : (symRun {} (packetCode .ht2) 0x5568 11) = some pkt2.res := by rfl

private def leafResult : Layer → Result | .ht0 => leaf0.res | .ht1 => leaf1.res | .ht2 => leaf2.res
private def packetResult : Layer → Result | .ht0 => pkt0.res | .ht1 => pkt1.res | .ht2 => pkt2.res

variable {l : Layer} {s t : MachineState} {n : Nat}

def leafRegs : List Reg := [.x6,.x9,.x24,.x28]

theorem leaf_run (pc : s.pc = leafPC l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps Signer.image s 5 5 t ∧ t.pc = chainPC l ∧
      RegsPreserved leafRegs s t ∧ t.mem = s.mem ∧
      t.getReg .x6 = s.getMem (chosen l) - s.getReg .x4 ∧ t.getReg .x24 = markAddr l 0 ∧
      t.getReg .x9 = 0 ∧ t.getReg .x28 = 0x6000 := by
  have ok : (leafResult l).obligs s := by
    cases l <;> simp only [leafResult,Result.obligs,leaf0.res,leaf1.res,leaf2.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,sp] <;> decide
  have run : Steps Signer.image s 5 5 ((leafResult l).toState s) := by
    cases l with
    | ht0 => exact symRun_sound leaf0 (leaf_at .ht0) s pc ok
    | ht1 => exact symRun_sound leaf1 (leaf_at .ht1) s pc ok
    | ht2 => exact symRun_sound leaf2 (leaf_at .ht2) s pc ok
  refine ⟨_,run,by cases l <;> rfl,SymState.regsPreserved (st := (leafResult l).st)
    (by cases l <;> rfl) s _,by cases l <;> rfl,?_,by cases l <;> rfl,
    by cases l <;> rfl,by cases l <;> rfl⟩
  cases l <;> simp only [leafResult,Result.toState,SymState.toState_getReg,
    leaf0.res,leaf1.res,leaf2.res,RegFile.get,E.eval,BinOp.eval,sp] <;> rfl

private theorem initial (pc : s.pc = chainPC l) (top : s.getReg .x8 = coeff n) :
    ∃ t, Steps Signer.image s 9 12 t ∧ t.pc = (site l).polyPC ∧ RegsPreserved chainRegs s t ∧
      t.mem = s.mem ∧ t.getReg .x30 = coeff n ∧ t.getReg .x29 = 0x5000 ∧
      t.getReg .x19 = evalPoint s ∧ acc t = (0,0,0) := by
  have code : CodeAt Signer.image (chainPC l + 0) ((LeafPoly.chainCode false).take 9) := by
    have sub := CodeAt.sub (site l).chain_at 0 9 (by cases l <;> decide)
    rw [image_eq] at sub
    exact sub
  have r := symRun_reloc LeafPoly.initialPart rfl code s (by rw [pc,add_zero]) True.intro
  exact ⟨_,r,bv_reloc_off _ 0 0x1024 36 (by decide),SymState.regsPreserved rfl _ _,
    rfl,top,rfl,rfl,rfl⟩

structure PacketExit (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = markPC l
  regs : RegsPreserved chainRegs s t
  frame : ∀ a, LeafPoly.OutsidePacket a → t.getMem a = s.getMem a
  pad : ∀ a ∈ [0x2020,0x2028,0x2030,0x2038], t.getMem a = 0
  step : t.getReg .x29 = 0
  last : t.getReg .x23 = BitVec.ofNat 64 (width l - 1)
  hdr : t.getReg .x30 = word l s

private theorem packet (pc : s.pc = chainPC l + 60) (src : s.getReg .x10 = 0x2000) :
    ∃ t, Steps Signer.image s 11 11 t ∧ PacketExit l s t ∧ acc t = acc s := by
  have ok : (packetResult l).obligs s := by
    cases l <;> simp only [packetResult,Result.obligs,pkt0.res,pkt1.res,pkt2.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,src] <;> decide
  let t := (packetResult l).toState s
  have run : Steps Signer.image s 11 11 t := by
    cases l with
    | ht0 => exact symRun_sound pkt0 (packet_at .ht0) s pc ok
    | ht1 => exact symRun_sound pkt1 (packet_at .ht1) s pc ok
    | ht2 => exact symRun_sound pkt2 (packet_at .ht2) s pc ok
  have mem (a : Word) : t.getMem a = if a = 0x2038 then 0 else
      if a = 0x2030 then 0 else if a = 0x2028 then 0 else if a = 0x2020 then 0 else s.getMem a := by
    cases l <;> simp only [t,Result.toState,packetResult,SymState.toState_getMem,
      pkt0.res,pkt1.res,pkt2.res,memEval,Addr.eval,E.eval,src] <;> rfl
  refine ⟨t,run,⟨by cases l <;> rfl,SymState.regsPreserved (st := (packetResult l).st)
    (by cases l <;> rfl) s _,?_,?_,by cases l <;> rfl,by cases l <;> rfl,
    by cases l <;> rfl⟩,by cases l <;> rfl⟩
  · intro a ha
    rw [mem]
    split_ifs <;> first | rfl | subst a; exact absurd ha (by unfold LeafPoly.OutsidePacket; decide)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [mem] <;> rfl

/-- Evaluate at the live position and chain digit, with the same
coefficient table throughout. -/
theorem chain_run (pc : s.pc = chainPC l) (pos : 0 < n) (bound : n ≤ 25)
    (top : s.getReg .x8 = coeff n) (src : s.getReg .x10 = 0x2000) :
    ∃ t, Steps Signer.image s (20+46*n) (23+67*n) t ∧ PacketExit l s t ∧
      acc t = LeafPoly.horner (LeafPoly.words s) (evalPoint s) (s.getReg .x26) n (0,0,0) := by
  obtain ⟨u,r,upc,ur,um,ui,beg,x,init⟩ := initial pc top
  obtain ⟨v,q,vpc,vr,vm,val⟩ := LeafPoly.Site.poly_run (site := site l) (s := u) n bound
    (by rw [if_neg pos.ne']; exact upc) ui beg
  rw [image_eq] at q
  have sv : RegsPreserved chainRegs s v := ur.trans vr (fun _ h => h) (by decide)
  obtain ⟨t,y,d,ta⟩ := packet (l := l) vpc ((sv _ (by decide)).trans src)
  refine ⟨t,((r.trans q).trans y).of_eq (by omega) (by omega),⟨d.pc,
    fun a h => (d.regs a h).trans (sv a h),?_,d.pad,d.step,d.last,?_⟩,?_⟩
  · intro a ha
    exact (d.frame a ha).trans (congrFun (vm.trans um) a)
  · rw [d.hdr,word,sv .x4 (by decide),sv .x9 (by decide)]
    rfl
  · have eq : LeafPoly.words u = LeafPoly.words s := by
      unfold LeafPoly.words MachineState.getMem
      rw [um]
    rw [ta,val,init,x,eq,ur .x26 (by decide)]

#print axioms leaf_run
#print axioms chain_run

end Alias29.U2752.LowerLeaf
