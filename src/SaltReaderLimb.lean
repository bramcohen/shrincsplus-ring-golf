import SaltReaderCode

namespace Alias29.U2752.SaltReader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false


section
abbrev Code := List (BitVec 32)
variable {im : Image} {s t u : MachineState} {a b : Code}

structure Run (im : Image) (s t : MachineState) (c : Code) : Prop where
  steps : Steps im s c.length c.length t
  pc : t.pc = s.pc + BitVec.ofNat 64 (4*c.length)
  mem : t.mem = s.mem

theorem Run.trans (f : Run im s t a) (g : Run im t u b) : Run im s u (a ++ b) := by
  refine ⟨?_, ?_, g.mem.trans f.mem⟩
  · rw [List.length_append]
    exact f.steps.trans g.steps
  · rw [g.pc, f.pc, List.length_append, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem Run.next (f : Run im s t a) (h : CodeAt im s.pc (a ++ b)) : CodeAt im t.pc b := by
  rw [f.pc]
  have q := CodeAt.sub h a.length b.length (by rw [List.length_append])
  rw [List.drop_left, List.take_length] at q
  exact q

theorem first (h : CodeAt im s.pc (a ++ b)) : CodeAt im s.pc a := by
  have q := CodeAt.sub h 0 a.length (by simp)
  rw [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_left] at q
  exact q

theorem Run.input (f : Run im s t a) {z : Bytes 2752} (hz : readBuffer s 80 2752 = z) :
    readBuffer t 80 2752 = z := by
  cases t
  cases s
  cases f.mem
  exact hz

/-- x28 holds the field. x9 and x30 carry the other limb and a saved
low fragment across a second load. -/
structure Field (im : Image) (s t : MachineState) (c : Code) (x : Word) : Prop
    extends Run im s t c where
  value : t.getReg .x28 = x
  hi : t.getReg .x9 = s.getReg .x9
  saved : t.getReg .x30 = s.getReg .x30

def loads (pos n : Nat) : Code :=
  [0x40000413, adjust (pos/64), 0x00043e03, shr (pos%64)] ++
    if pos%64 + n ≤ 64 then [] else [0x00843e83, liftNext (64-pos%64), 0x01de6e33]

private def prep (s : MachineState) (pos : Nat) :=
  execInstrBr (execInstrBr s (.ADDI .x8 .x0 1024)) (.ADDI .x8 .x8 (displacement (pos/64)))

variable {pos n : Nat} {z : Bytes 2752}

private theorem raw (h : CodeAt im s.pc (loads pos n)) (hz : readBuffer s 80 2752 = z)
    (bound : pos+n ≤ 22016) (nz : 0 < n) (size : n ≤ 64) :
    ∃ t, Run im s t (loads pos n) ∧
      (t.getReg .x28).extractLsb' 0 n = z.extractLsb' pos n ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x30 = s.getReg .x30 := by
  let v := prep s pos
  have ptr : v.getReg .x8 = addr (pos/64) := offset (by omega)
  have pre : Steps im s 2 2 v := by
    have f := (h.tail.fetch (execInstrBr s (.ADDI .x8 .x0 1024)) rfl).trans (decode_adjust _)
    exact .step (h.fetch s rfl) rfl (.step f rfl (.refl _))
  have read := read_eq (s := v) hz bound
  have lo : fetch im v = some (.base (.LD .x28 .x8 0)) := h.tail.tail.fetch v rfl
  have shift := (h.tail.tail.tail.fetch (lower v) rfl).trans (decode_shr _)
  by_cases fits : pos%64 + n ≤ 64
  · obtain ⟨run, val, _⟩ := one_word bound nz fits ptr lo shift
    rw [loads, if_pos fits]
    refine ⟨_, ⟨pre.trans run, ?_, rfl⟩, val.trans read, rfl, rfl⟩
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 16#64
    simp only [BitVec.add_assoc]
    rfl
  · rw [loads, if_neg fits] at h ⊢
    have rest := h.tail.tail.tail.tail
    have next : fetch im (right v pos) = some (.base (.LD .x29 .x8 8)) :=
      rest.fetch _ rfl
    have up := (rest.tail.fetch (upper v pos) rfl).trans (decode_next _)
    have last : fetch im (left v pos) = some (.base (.OR .x28 .x28 .x29)) :=
      rest.tail.tail.fetch _ rfl
    obtain ⟨run, val, _⟩ := two_words bound size (by omega) ptr lo shift next up last
    refine ⟨_, ⟨pre.trans run, ?_, rfl⟩, val.trans read, rfl, rfl⟩
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 28#64
    simp only [BitVec.add_assoc]
    rfl

def field (pos n : Nat) : Code :=
  if n = 0 then [0x00000e13] else loads pos n ++ [shl (64-n), shr (64-n)]

private theorem clip (w : Word) (nz : 0 < n) (size : n ≤ 64) :
    w <<< (BitVec.ofNat 6 (64-n)).toNat >>> (BitVec.ofNat 6 (64-n)).toNat =
      (w.extractLsb' 0 n).setWidth 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64-n < 2^6 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  simp [hi, show 64-n+i < 64 ↔ i < n by omega]

theorem field_run (h : CodeAt im s.pc (field pos n)) (hz : readBuffer s 80 2752 = z)
    (bound : pos+n ≤ 22016) (size : n ≤ 64) :
    ∃ t, Field im s t (field pos n) ((z.extractLsb' pos n).setWidth 64) := by
  rw [field] at h ⊢
  by_cases zero : n = 0
  · subst n
    rw [if_pos rfl] at h ⊢
    refine ⟨execInstrBr s (.ADDI .x28 .x0 0), ⟨⟨.step (h.fetch _ rfl) rfl (.refl _), rfl,
      rfl⟩, ?_, rfl, rfl⟩⟩
    change 0#64 = _
    rw [show z.extractLsb' pos 0 = 0#0 from Subsingleton.elim ..]
    rfl
  · rw [if_neg zero] at h ⊢
    have nz := Nat.pos_of_ne_zero zero
    obtain ⟨u,r,val,hi,saved⟩ := raw (first h) hz bound nz size
    have rest := r.next h
    let v := execInstrBr u (.SLLI .x28 .x28 (BitVec.ofNat 6 (64-n)))
    let t := execInstrBr v (.SRLI .x28 .x28 (BitVec.ofNat 6 (64-n)))
    have run : Run im u t [shl (64-n), shr (64-n)] := by
      refine ⟨.step ((rest.fetch u rfl).trans (decode_shl _)) rfl
        (.step ((rest.tail.fetch v rfl).trans (decode_shr _)) rfl (.refl _)), ?_, rfl⟩
      change u.pc + 4#64 + 4#64 = u.pc + 8#64
      rw [BitVec.add_assoc]
      rfl
    refine ⟨t, ⟨r.trans run, ?_, hi, saved⟩⟩
    rw [← val, ← clip _ nz size]
    rfl

theorem field_size (pos n : Nat) : (field pos n).length ≤ 9 := by
  unfold field loads
  split
  · decide
  · split <;> simp
end

variable {im : Image} {s t : MachineState} {p q n m : Nat} {z : Bytes 2752}

/-- Little-endian concatenation, with the first field in the low bits. -/
def limb (z : Bytes 2752) (p n q m : Nat) : Word :=
  (z.extractLsb' q m ++ z.extractLsb' p n).setWidth 64

def collect (p n q m : Nat) : Code :=
  if n = 0 then field q m else if m = 0 then field p n else
    field p n ++ ([0x000e0f13] ++ (field q m ++ [shl n, 0x01cf6e33]))

structure Limb (im : Image) (s t : MachineState) (c : Code) (x : Word) : Prop
    extends Run im s t c where
  value : t.getReg .x28 = x
  hi : t.getReg .x9 = s.getReg .x9

private theorem combine (x : BitVec n) (y : BitVec m) (h : n < 64) :
    x.setWidth 64 ||| (y.setWidth 64 <<< (BitVec.ofNat 6 n).toNat) = (y ++ x).setWidth 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases small : i < n
  · simp [hi, small]
  · rw [BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt small)]
    simp [hi, small, show i-n < 64 by omega]

theorem collect_run (h : CodeAt im s.pc (collect p n q m)) (hz : readBuffer s 80 2752 = z)
    (left : p+n ≤ 22016) (right : q+m ≤ 22016) (size : n+m ≤ 64) :
    ∃ t, Limb im s t (collect p n q m) (limb z p n q m) := by
  rw [collect] at h ⊢
  by_cases nl : n = 0
  · subst n
    rw [if_pos rfl] at h ⊢
    obtain ⟨u,r⟩ := field_run h hz right (by omega)
    refine ⟨u, ⟨r.toRun, r.value.trans ?_, r.hi⟩⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp
  rw [if_neg nl] at h ⊢
  by_cases nr : m = 0
  · subst m
    rw [if_pos rfl] at h ⊢
    obtain ⟨u,r⟩ := field_run h hz left (by omega)
    refine ⟨u, ⟨r.toRun, r.value.trans ?_, r.hi⟩⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    split
    · rfl
    · rw [BitVec.getLsbD_of_ge _ i (by omega), BitVec.getLsbD_of_ge _ (i-n) (by omega)]
  rw [if_neg nr] at h ⊢
  obtain ⟨a,ra⟩ := field_run (first h) hz left (by omega)
  have ha := ra.next h
  let b := execInstrBr a (.ADDI .x30 .x28 0)
  have ab : Run im a b [0x000e0f13] := ⟨.step (ha.fetch a rfl) rfl (.refl _), rfl, rfl⟩
  have hb := ab.next ha
  obtain ⟨c,rc⟩ := field_run (first hb) ((ra.trans ab).input hz) right (by omega)
  have hc := rc.next hb
  let d := execInstrBr c (.SLLI .x28 .x28 (BitVec.ofNat 6 n))
  let e := execInstrBr d (.OR .x28 .x30 .x28)
  have ce : Run im c e [shl n, 0x01cf6e33] := by
    refine ⟨.step ((hc.fetch c rfl).trans (decode_shl _)) rfl
      (.step (hc.tail.fetch d rfl) rfl (.refl _)), ?_, rfl⟩
    change c.pc + 4#64 + 4#64 = c.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  refine ⟨e, ⟨ra.trans (ab.trans (rc.trans ce)), ?_, rc.hi.trans ra.hi⟩⟩
  change c.getReg .x30 ||| (c.getReg .x28 <<< (BitVec.ofNat 6 n).toNat) = _
  have saved : b.getReg .x30 = a.getReg .x28 := BitVec.add_zero _
  rw [rc.saved, saved, ra.value, rc.value, combine _ _ (by omega)]
  rfl

theorem size_split (p n q m : Nat) : (collect p n q m).length ≤ 21 := by
  have := field_size p n
  have := field_size q m
  unfold collect
  split
  · omega
  split
  · omega
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end Alias29.U2752.SaltReader
