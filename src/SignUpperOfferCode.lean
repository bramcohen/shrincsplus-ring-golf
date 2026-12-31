import SignStoreBounds
import WordMem
import SignOfferUpperCode

/-! Lower tree copies of _offer from generators/ht3_image_2752.py.
The callback address and backward jump vary by level. The shared
budget, spill and epilogue blocks follow the owner offer proof. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000

/-- Index by the target of the offer, i.e. the parent level. -/
abbrev Tree := OfferUpper.Level

def Tree.base : Tree → Word
  | .one => 0x3d20 | .two => 0x4834 | .three => 0x5338

def Tree.callback : Tree → Word
  | .one => 0x2648 | .two => 0x2c10 | .three => 0x316c

def Tree.link : Tree → Word
  | .one => 0x1f74 | .two => 0x1e10 | .three => 0x1c88

def Tree.seek : Tree → Word
  | .one => 0x3954 | .two => 0x4428 | .three => 0x4f2c

def Tree.rightOut : Tree → Word
  | .one => 0x3c34 | .two => 0x4748 | .three => 0x524c

def Tree.pc (h : Tree) (i : Nat) := h.base + BitVec.ofNat 64 (4*i)

def code (h : Tree) : List (BitVec 32) :=
  [0x0101e403, 0x0c040c63, 0xfff40413, 0x0081a823, 0x0041bc23, 0x0261b023,
   0x0271b423, 0x0311b823, 0x0321bc23, 0x05a1b023, 0x05b1b423, 0x05c1b823,
   0x05d1bc23, 0x07e1b023, 0x07f1b423, 0x0081b583, 0x0008b603, 0x0088b683,
   0x00093783, 0x00893803,
   (match h with | .one => 0x00002437 | _ => 0x00003437),
   (match h with | .one => 0x648400e7 | .two => 0xc10400e7 | .three => 0x16c400e7),
   0x000b21b7, 0x0181b203,
   0x0201b303, 0x0281b383, 0x0301b883, 0x0381b903, 0x0401bd03, 0x0481bd83,
   0x0501be03, 0x0581be83, 0x0601bf03, 0x0681bf83, 0xffc50493, 0x04048a63,
   0x02051663, 0x0101e403, 0x04040263, 0x00000293, 0x00002537, 0x04000593,
   0x04050613, 0x0081b403, 0x00853423, 0xe60390e3,
   (match h with | .one => 0xb7dff06f | _ => 0xb3dff06f), 0x00039463,
   0x000d1e63, 0x0008b603, 0x0088b683, 0x00093783, 0x00893803, 0x00100513,
   0x0080006f, 0x00000513, 0x0001b083, 0x00008067]

theorem code_at (h : Tree) : CodeAt image h.base (code h) := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev part (i n : Nat) := ((code .one).drop i).take n
def post (r : Result) (s : MachineState) (p : Word) :=
  r.st.toState s (r.pc.eval s + (p - 0x1000#64))

theorem run (h : Tree) (i n : Nat) {r : Result}
    (hr : symRun {} (part i n) 0x1000#64 n = some r) (hi : i+n ≤ 58)
    (indep : allPcIndep (part i n) = true) (same : ((code h).drop i).take n = part i n)
    (s : MachineState) (pc : s.pc = h.pc i) (ok : r.obligs s) :
    Steps image s r.steps r.cycles (post r s (h.pc i)) :=
  symRun_reloc hr indep (same ▸ CodeAt.sub (code_at h) i n (show _ from hi)) s pc ok

abbrev budget.res : Result := eval% ((symRun {} (part 0 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem budget : (symRun {} (part 0 2) 0x1000#64 2) = some budget.res := Eq.refl (some budget.res)
#print axioms budget
abbrev save.res : Result := eval% ((symRun {} (part 2 14) 0x1000#64 14).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem save : (symRun {} (part 2 14) 0x1000#64 14) = some save.res := Eq.refl (some save.res)
#print axioms save
abbrev pair.res : Result := eval% ((symRun {} (part 16 4) 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pair : (symRun {} (part 16 4) 0x1000#64 4) = some pair.res := Eq.refl (some pair.res)
#print axioms pair
abbrev call1.res : Result := eval% ((symRun {} (part 20 2) 0x3d70#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem call1 : (symRun {} (part 20 2) 0x3d70#64 2) = some call1.res := Eq.refl (some call1.res)
#print axioms call1
abbrev call2.res : Result := eval% ((symRun {} (((code .two).drop 20).take 2) 0x4884#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem call2 : (symRun {} (((code .two).drop 20).take 2) 0x4884#64 2) = some call2.res := Eq.refl (some call2.res)
#print axioms call2
abbrev call3.res : Result := eval% ((symRun {} (((code .three).drop 20).take 2) 0x5388#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem call3 : (symRun {} (((code .three).drop 20).take 2) 0x5388#64 2) = some call3.res := Eq.refl (some call3.res)
#print axioms call3
abbrev restore.res : Result := eval% ((symRun {} (part 22 14) 0x1000#64 14).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem restore : (symRun {} (part 22 14) 0x1000#64 14) = some restore.res := Eq.refl (some restore.res)
#print axioms restore
abbrev status.res : Result := eval% ((symRun {} (part 36 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem status : (symRun {} (part 36 1) 0x1000#64 1) = some status.res := Eq.refl (some status.res)
#print axioms status
abbrev remaining.res : Result := eval% ((symRun {} (part 37 2) 0x1000#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem remaining : (symRun {} (part 37 2) 0x1000#64 2) = some remaining.res := Eq.refl (some remaining.res)
#print axioms remaining
abbrev ports.res : Result := eval% ((symRun {} (part 39 7) 0x1000#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem ports : (symRun {} (part 39 7) 0x1000#64 7) = some ports.res := Eq.refl (some ports.res)
#print axioms ports
abbrev seek1.res : Result := eval% ((symRun {} (part 46 1) 0x3dd8#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem seek1 : (symRun {} (part 46 1) 0x3dd8#64 1) = some seek1.res := Eq.refl (some seek1.res)
#print axioms seek1
abbrev seek2.res : Result := eval% ((symRun {} (((code .two).drop 46).take 1) 0x48ec#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem seek2 : (symRun {} (((code .two).drop 46).take 1) 0x48ec#64 1) = some seek2.res := Eq.refl (some seek2.res)
#print axioms seek2
abbrev seek3.res : Result := eval% ((symRun {} (((code .three).drop 46).take 1) 0x53f0#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem seek3 : (symRun {} (((code .three).drop 46).take 1) 0x53f0#64 1) = some seek3.res := Eq.refl (some seek3.res)
#print axioms seek3
abbrev batch.res : Result := eval% ((symRun {} (part 47 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem batch : (symRun {} (part 47 1) 0x1000#64 1) = some batch.res := Eq.refl (some batch.res)
#print axioms batch
abbrev twin.res : Result := eval% ((symRun {} (part 48 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem twin : (symRun {} (part 48 1) 0x1000#64 1) = some twin.res := Eq.refl (some twin.res)
#print axioms twin
abbrev selected.res : Result := eval% ((symRun {} (part 49 6) 0x1000#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem selected : (symRun {} (part 49 6) 0x1000#64 6) = some selected.res := Eq.refl (some selected.res)
#print axioms selected
abbrev miss.res : Result := eval% ((symRun {} (part 55 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem miss : (symRun {} (part 55 1) 0x1000#64 1) = some miss.res := Eq.refl (some miss.res)
#print axioms miss
abbrev link.res : Result := eval% ((symRun {} (part 56 1) 0x1000#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem link : (symRun {} (part 56 1) 0x1000#64 1) = some link.res := Eq.refl (some link.res)
#print axioms link

/-- The register snapshot shared between callback entry and resumption. -/
structure Snapshot where
  node : Word
  root : Word
  pass : Word
  left : Word
  right : Word
  twins : Word
  radix : Word
  last : Word
  r29 : Word
  r30 : Word
  r31 : Word

def regs (s : MachineState) : Snapshot :=
  ⟨s.getReg .x4,s.getReg .x6,s.getReg .x7,s.getReg .x17,s.getReg .x18,
   s.getReg .x26,s.getReg .x27,s.getReg .x28,s.getReg .x29,s.getReg .x30,s.getReg .x31⟩

def saved (s : MachineState) : Snapshot :=
  ⟨s.getMem 0xb2018,s.getMem 0xb2020,s.getMem 0xb2028,s.getMem 0xb2030,
   s.getMem 0xb2038,s.getMem 0xb2040,s.getMem 0xb2048,s.getMem 0xb2050,
   s.getMem 0xb2058,s.getMem 0xb2060,s.getMem 0xb2068⟩

def count (s : MachineState) := s.getWord32 0xb2010

def Entry (p : Word) : Prop :=
  0xc0000 ≤ p.toNat ∧ p.toNat + 32 ≤ 0x1000000 ∧ p.toNat % 8 = 0

def Pair (a : Snapshot) := Entry a.left ∧ Entry a.right

def Children (s : MachineState) (a : Snapshot) (t : MachineState) : Prop :=
  t.getReg .x12 = s.getMem a.left ∧ t.getReg .x13 = s.getMem (a.left + 8) ∧
  t.getReg .x15 = s.getMem a.right ∧ t.getReg .x16 = s.getMem (a.right + 8)

theorem Entry.valid {p : Word} (e : Entry p) (k : Word) (off : k = 0 ∨ k = 8) :
    accessValid (p + k) 8 = true := by
  unfold Entry at e
  have hk : k.toNat = 0 ∨ k.toNat = 8 := by rcases off with rfl|rfl <;> decide
  apply accessValid_of_nat <;> rw [BitVec.toNat_add,
    Nat.mod_eq_of_lt (show p.toNat + k.toNat < 2^64 by omega)]
  · unfold MEMORY_BYTES; omega
  · omega

/-- Reload the saved return address and execute JALR. -/
theorem return_run {h : Tree} {s : MachineState} (pc : s.pc = h.pc 56)
    (ctrl : s.getReg .x3 = 0xb2000) (ra : s.getMem 0xb2000 = h.link) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = h.link ∧ t.getReg .x10 = s.getReg .x10 ∧
      regs t = regs s ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem ∧
      ∀ z a, Children z a s → Children z a t := by
  have ok : link.res.obligs s := by
    change accessValid (s.getReg .x3 + 0) 8 = true
    rw [ctrl]; decide
  have r := run h 56 1 link (by decide) (by decide) rfl s pc ok
  let u := post link.res s (h.pc 56)
  have up : u.pc = h.pc 57 := by cases h <;> rfl
  have a : u.getReg .x1 = h.link := by
    change s.getMem (s.getReg .x3) = _
    rw [ctrl,ra]
  refine ⟨_,r.trans (Steps.of_ret (code_at h) 57 rfl u up),?_,rfl,rfl,rfl,rfl,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [a]
    cases h <;> rfl
  · exact fun _ _ g => g

end Alias29.U2752.Signer.Scan.Stores.UpperOffer
