import Alias29FieldDivide
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
section
variable {im : Image} {base : Word}

def loaded (s : MachineState) (a i : Nat) :=
  s.getReg .x7 = (BitVec.ofNat 16 (Alias29.Alphabet.word a i)).zeroExtend 64

theorem addrEq (x b d : Word) :
    ((x <<< (1 : Nat)) + b + d) = BitVec.ofNat 64 (b.toNat+d.toNat+2*x.toNat) := by
  rw [BitVec.add_assoc,BitVec.add_comm,BitVec.ofNat_add,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]
  congr 1

theorem loadedAt {s : MachineState} {d : Word} (t w : Word) (x : Word) {a : Nat}
    (hx : s.getReg .x7 = (rv64_remu x w <<< (1 : Nat)) + t)
    (hw : w ≠ 0#64) (h : Reads (readHalf s d) a w.toNat (t.toNat+d.toNat)) :
    loaded (readHalf s d) a (x.toNat % w.toNat) := by
  unfold loaded
  change ((readHalf s d).getHalfword (s.getReg .x7 + d)).zeroExtend 64 = _
  rw [hx,addrEq,rv64_remu,if_neg (by simpa using hw),BitVec.toNat_umod]
  rw [h _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (fun he => hw (BitVec.eq_of_toNat_eq he))))]

def front (s : MachineState) := rv64_divu (s.getMem 4168 >>> (14 : Nat)) 5265
def wideAt (s : MachineState) (b r : Word) :=
  let x := rv64_remu (s.getMem (b+80) >>> (2 : Nat)) r
  let y := rv64_remu (s.getMem (b+88) >>> (1 : Nat)) r
  let lo := x+y*r
  let hi := rv64_mulhu y r + (if BitVec.ult lo (y*r) then 1 else 0)
  ((hi <<< (16 : Nat)) ||| (lo >>> (48 : Nat)), (lo <<< (16 : Nat)) >>> (16 : Nat))

theorem fixWide (s : MachineState) (h5 : s.getReg .x5 = 4096#64) (hr : s.getMem 16776328 = radix) :
    wideAt s (s.getReg .x5) (s.getMem 16776328) = pair s := by rw [h5,hr];rfl
theorem load0 (base : Word) (s : MachineState) (h : Bank s) :
    loaded (st0 base s) Alias29.Alphabet.top ((front s).toNat % 255) := by
  have g := (mem0 base s).bank h
  have hx : (post base 0 b0.res s).getReg .x7 = (rv64_remu (front s) 255#64 <<< (1 : Nat)) + 16760832#64 := rfl
  exact loadedAt (d:=0) 16760832#64 255#64 (front s) hx (by decide) g.top
theorem load1 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) (h17 : s.getReg .x17 = 16760832#64) :
    loaded (st1 base s) Alias29.Alphabet.second ((s.getReg .x15).toNat % 255) := by
  have g := (mem1 base s h5).bank h
  have hx : (post base 52 b1.res s).getReg .x7 = (rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=510) 16760832#64 255#64 (s.getReg .x15) hx (by decide) g.second
theorem load2 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) :
    loaded (st2 base s) Alias29.Alphabet.guard ((s.getReg .x15).toNat % 255) := by
  have g := (mem2 base s h5).bank h
  have hx : (post base 68 b2.res s).getReg .x7 = (rv64_remu (s.getReg .x15) (s.getReg .x6) <<< (1 : Nat)) + 16768792#64 := rfl
  rw [h6] at hx
  exact loadedAt (d:=0) 16768792#64 255#64 (s.getReg .x15) hx (by decide) g.guard
theorem load3 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (hr : s.getMem 16776328 = radix) :
    loaded (st3 base s) Alias29.Alphabet.middle ((combine (pair s).1 (pair s).2).toNat % 1445) := by
  have g := (mem3 base s h5).bank h
  have hx : (post base 85 b3.res s).getReg .x7 = (rv64_remu (combine (wideAt s (s.getReg .x5) (s.getMem 16776328)).1 (wideAt s (s.getReg .x5) (s.getMem 16776328)).2) 1445#64 <<< (1 : Nat)) + 16761852#64 := rfl
  rw [fixWide s h5 hr] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (combine (pair s).1 (pair s).2) hx (by decide) g.middle
theorem load4 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    loaded (st4 base s) Alias29.Alphabet.middle ((combine (s.getReg .x16) (s.getReg .x14)).toNat % 1445) := by
  have g := (mem4 base s h5).bank h
  have hx : (post base 124 b4.res s).getReg .x7 = (rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (combine (s.getReg .x16) (s.getReg .x14)) hx (by decide) g.middle
theorem load5 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    loaded (st5 base s) Alias29.Alphabet.middle ((combine (s.getReg .x16) (s.getReg .x14)).toNat % 1445) := by
  have g := (mem5 base s h5).bank h
  have hx : (post base 144 b5.res s).getReg .x7 = (rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (combine (s.getReg .x16) (s.getReg .x14)) hx (by decide) g.middle
theorem load6 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    loaded (st6 base s) Alias29.Alphabet.middle ((combine (s.getReg .x16) (s.getReg .x14)).toNat % 1445) := by
  have g := (mem6 base s h5).bank h
  have hx : (post base 164 b6.res s).getReg .x7 = (rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (combine (s.getReg .x16) (s.getReg .x14)) hx (by decide) g.middle
theorem load7 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    loaded (st7 base s) Alias29.Alphabet.middle ((combine (s.getReg .x16) (s.getReg .x14)).toNat % 1445) := by
  have g := (mem7 base s h5).bank h
  have hx : (post base 184 b7.res s).getReg .x7 = (rv64_remu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (combine (s.getReg .x16) (s.getReg .x14)) hx (by decide) g.middle
theorem load8 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    loaded (st8 base s) Alias29.Alphabet.middle ((s.getReg .x14).toNat % 1445) := by
  have g := (mem8 base s h5).bank h
  have hx : (post base 204 b8.res s).getReg .x7 = (rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16761852#64 1445#64 (s.getReg .x14) hx (by decide) g.middle
theorem load9 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) :
    loaded (st9 base s) Alias29.Alphabet.last ((s.getReg .x14).toNat % 2025) := by
  have g := (mem9 base s h5).bank h
  have hx : (post base 220 b9.res s).getReg .x7 = (rv64_remu (s.getReg .x14) 2025#64 <<< (1 : Nat)) + 16764742#64 := rfl
  exact loadedAt (d:=0) 16764742#64 2025#64 (s.getReg .x14) hx (by decide) g.last
theorem load10 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    loaded (st10 base s) Alias29.Alphabet.last ((s.getReg .x14).toNat % 2025) := by
  have g := (mem10 base s h5).bank h
  have hx : (post base 239 b10.res s).getReg .x7 = (rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16764742#64 2025#64 (s.getReg .x14) hx (by decide) g.last
theorem load11 (base : Word) (s : MachineState) (h : Bank s) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    loaded (st11 base s) Alias29.Alphabet.last ((s.getReg .x14).toNat % 2025) := by
  have g := (mem11 base s h5).bank h
  have hx : (post base 255 b11.res s).getReg .x7 = (rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + (s.getReg .x17) := rfl
  rw [h6,h17] at hx
  exact loadedAt (d:=0) 16764742#64 2025#64 (s.getReg .x14) hx (by decide) g.last
#print axioms load0
#print axioms load3
#print axioms load11
end

variable {im : Image} {base : Word}

abbrev Mem := Word → Word
def nib (x : Word) : Byte := (x &&& 15#64).truncate 8
def merge4 (old x : Word) (k : Nat) (last : Bool) :=
  let a := replaceByte old k (nib x)
  let y := x >>> (4 : Nat)
  let b := replaceByte a (k+1) (nib y)
  let z := y >>> (4 : Nat)
  if last then replaceByte b (k+2) ((z &&& 31#64).truncate 8) else
    replaceByte (replaceByte b (k+2) (nib z)) (k+3) (nib (z >>> (4 : Nat)))
def put (old : Mem) (b : Word) (k : Nat) (last : Bool) (x : Word) : Mem :=
  fun a => if a=b then merge4 (old b) x k last else old a
def write (old : Mem) (pos a i : Nat) :=
  put old (BitVec.ofNat 64 (5120+8*(pos/2))) (4*(pos%2)) (pos==11)
    ((BitVec.ofNat 16 (Alias29.Alphabet.word a i)).zeroExtend 64)
theorem store1 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st1 base s).mem = write s.mem 0 a i := by
  have h : (st1 base s).mem = put s.mem (s.getReg .x5 + 1024) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store2 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st2 base s).mem = write s.mem 1 a i := by
  have h : (st2 base s).mem = put s.mem (s.getReg .x5 + 1024) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store3 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st3 base s).mem = write s.mem 11 a i := by
  have h : (st3 base s).mem = put s.mem (s.getReg .x5 + 1064) 4 true (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store4 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st4 base s).mem = write s.mem 2 a i := by
  have h : (st4 base s).mem = put s.mem (s.getReg .x5 + 1032) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store5 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st5 base s).mem = write s.mem 3 a i := by
  have h : (st5 base s).mem = put s.mem (s.getReg .x5 + 1032) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store6 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st6 base s).mem = write s.mem 4 a i := by
  have h : (st6 base s).mem = put s.mem (s.getReg .x5 + 1040) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store7 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st7 base s).mem = write s.mem 5 a i := by
  have h : (st7 base s).mem = put s.mem (s.getReg .x5 + 1040) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store8 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st8 base s).mem = write s.mem 6 a i := by
  have h : (st8 base s).mem = put s.mem (s.getReg .x5 + 1048) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store9 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st9 base s).mem = write s.mem 7 a i := by
  have h : (st9 base s).mem = put s.mem (s.getReg .x5 + 1048) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store10 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st10 base s).mem = write s.mem 8 a i := by
  have h : (st10 base s).mem = put s.mem (s.getReg .x5 + 1056) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store11 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st11 base s).mem = write s.mem 9 a i := by
  have h : (st11 base s).mem = put s.mem (s.getReg .x5 + 1056) 4 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
theorem store12 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    {a i : Nat} (h7 : loaded s a i) :
    (st12 base s).mem = write s.mem 10 a i := by
  have h : (st12 base s).mem = put s.mem (s.getReg .x5 + 1064) 0 false (s.getReg .x7) := rfl
  unfold loaded at h7
  rw [h,h5,h7]
  rfl
#print axioms store1
#print axioms store3
end Alias29.Images.Fields
