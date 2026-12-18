import Alias29FieldMeta
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 70000
set_option maxRecDepth 3200

def coord (x : Accepted) := (layout x).1
def Inputs (s : MachineState) (x : Accepted) :=
  s.getReg .x16 = BitVec.ofNat 64 (coord x).2.1.val ∧
  s.getReg .x13 = BitVec.ofNat 64 (coord x).2.2.1.val ∧
  s.getReg .x12 = BitVec.ofNat 64 (coord x).2.2.2.val

theorem ofCheck {s : MachineState} {a : BitVec 256} (g : good (limbs (answer a)))
    (h : Check.ResultAt s (Check.expected a)) : Inputs s ⟨answer a,g⟩ := by
  rw [Check.expected,dif_pos g] at h
  exact h.2.2

def header (m : Mem) (x : Accepted) :=
  let p := coord x
  let n := height p.2.1.val p.2.2.2.val
  view m (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val) (BitVec.ofNat 64 p.2.2.1.val)
    (BitVec.ofNat 64 p.2.2.2.val) (BitVec.ofNat 64 (route x).2.val)
    (BitVec.ofNat 64 ((route x).1.val%2^n)) (BitVec.ofNat 64 n)

def physical (m : Mem) (x : Accepted) :=
  serialize (header m x) (Alphabet.decode (payloadRank x))

theorem toWord {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem headerEq (base : Word) {s : MachineState} {a : BitVec 256} (h : Check.Words s a)
    (g : good (limbs (answer a))) (i : Inputs s ⟨answer a,g⟩) :
    (st0 base s).mem = header s.mem ⟨answer a,g⟩ := by
  let x : Accepted := ⟨answer a,g⟩
  obtain ⟨c,y,r⟩ := i
  have hc : (coord x).2.1.val < 2^64 :=
    lt_trans (coord x).2.1.isLt (by decide : 992 < 2^64)
  have hr : (coord x).2.2.2.val < 2^64 :=
    lt_trans (coord x).2.2.2.isLt (by decide : 412 < 2^64)
  rw [metaView,c,y,r]
  dsimp only
  rw [depth _ _ hc hr,toWord (firstNat s a h g),toWord (routeN s a h g),toWord (headNat s a h g _ _)]
  rfl
theorem physicalEq (base : Word) {s : MachineState} {a : BitVec 256}
    (h : Check.Words s a) (g : good (limbs (answer a))) (i : Inputs s ⟨answer a,g⟩)
    (ha : At s 16760832 alphabet) (hr : At s 16775792 ro) :
    (suffix0 base s).mem = physical s.mem ⟨answer a,g⟩ := by
  rw [bytes base h g ha hr,headerEq base h g i]
  rfl

theorem run {s : MachineState} {a : BitVec 256} {im : Image} {base : Word}
    (code : Here im base) (hp : s.pc = base)
    (h : Check.Words s a) (g : good (limbs (answer a))) (i : Inputs s ⟨answer a,g⟩)
    (ha : At s 16760832 alphabet) (hr : At s 16775792 ro) :
    ∃ t, Steps im s 283 397 t ∧ Returned s t ∧ Preserve s t ∧
      t.mem = physical s.mem ⟨answer a,g⟩ := by
  have hs := part0 code s (by rw [hp,pc,show BitVec.ofNat 64 (4*0)=0#64 from rfl,BitVec.add_zero])
  exact ⟨_,hs.1,hs.2,frame0 base s,physicalEq base h g i ha hr⟩
#print axioms run
end Alias29.Images.Fields
