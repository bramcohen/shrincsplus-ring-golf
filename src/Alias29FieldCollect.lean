import Alias29FieldStore
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 20000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

theorem loaded.cast {s : MachineState} {a i j : Nat} (h : loaded s a i) (e : i = j) :
    loaded s a j := e ▸ h
theorem Preserve.mid {s t : MachineState} (g : Preserve s t) : Fields.mid t = Fields.mid s := by
  unfold Fields.mid limbW limbZ
  rw [g 4176 (by unfold Outside;decide),g 4184 (by unfold Outside;decide)]
theorem Preserve.rad {s t : MachineState} (g : Preserve s t) (h : s.getMem 16776328 = radix) :
    t.getMem 16776328 = radix := (g _ (by unfold Outside;decide)).trans h
theorem mdigit {x y : Word} {n : Nat} (h : Lane x y n) :
    (combine x y).toNat%1445 = n%1445 := digitLane h
def leftOp (e : E) : E := match e with | .bin _ a _ => a | _ => e
theorem divOp (s : MachineState) (e : E) (w : Word)
    (h : e = .bin .divu (leftOp e) (.c w)) :
    e.eval s = rv64_divu ((leftOp e).eval s) w :=
  congrArg (E.eval s) h
theorem divX14 (s : MachineState) (r : Result) (base : Word) (i : Nat) (u w : Word)
    (h : r.st.regs.get .x14 = .bin .divu (leftOp (r.st.regs.get .x14)) (.c w))
    (he : (leftOp (r.st.regs.get .x14)).eval s = u) :
    (readHalf (post base i r s) 0).getReg .x14 = rv64_divu u w :=
  (divOp s _ w h).trans (congrArg (fun x => rv64_divu x w) he)
theorem divX16 (s : MachineState) (r : Result) (base : Word) (i : Nat) (u w : Word)
    (h : r.st.regs.get .x16 = .bin .divu (leftOp (r.st.regs.get .x16)) (.c w))
    (he : (leftOp (r.st.regs.get .x16)).eval s = u) :
    (readHalf (post base i r s) 0).getReg .x16 = rv64_divu u w :=
  (divOp s _ w h).trans (congrArg (fun x => rv64_divu x w) he)
theorem high3 (base : Word) (s : MachineState) :
    (st3 base s).getReg .x16 =
      rv64_divu (wideAt s (s.getReg .x5) (s.getMem 16776328)).1 1445 := by
  exact divX16 s b3.res base 85 _ 1445 rfl rfl
theorem low3 (base : Word) (s : MachineState) :
    (st3 base s).getReg .x14 =
      let u := wideAt s (s.getReg .x5) (s.getMem 16776328)
      rv64_divu (combine u.1 u.2) 1445 := by
  exact divX14 s b3.res base 85 _ 1445 rfl rfl
theorem next3 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
    (hr : s.getMem 16776328 = radix) :
    Lane ((st3 base s).getReg .x16) ((st3 base s).getReg .x14) (mid s/1445) := by
  rw [high3,low3,fixWide s h5 hr]
  exact nextLane (initialLane s)
def seq12 (m : Mem) (u v : Nat) : Mem := write m 10 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025/2025%2025)
theorem collect12 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025/2025%2025)) :
    (suffix12 base s).mem = seq12 s.mem u v := by
  exact store12 base s h5 h7
def seq11 (m : Mem) (u v : Nat) : Mem := seq12 (write m 9 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025%2025)) u v
theorem collect11 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025%2025)) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) (h14 : (s.getReg .x14).toNat = v/1445/1445/1445/1445/1445/1445/2025/2025) (h : Bank s) :
    (suffix11 base s).mem = seq11 s.mem u v := by
  have g := mem11 base s h5
  have l := load11 base s h h5 h6 h17
  rw [h14] at l
  unfold suffix11 seq11
  rw [←store11 base s h5 h7]
  exact collect12 base (st11 base s) u v h5 l 
def seq10 (m : Mem) (u v : Nat) : Mem := seq11 (write m 8 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445%2025)) u v
theorem collect10 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445%2025)) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) (h14 : (s.getReg .x14).toNat = v/1445/1445/1445/1445/1445/1445/2025) (h : Bank s) :
    (suffix10 base s).mem = seq10 s.mem u v := by
  have g := mem10 base s h5
  have l := load10 base s h h5 h6 h17
  rw [h14] at l
  have hq : (st10 base s).getReg .x14 = rv64_divu (s.getReg .x14) (s.getReg .x6) := rfl
  rw [h6] at hq
  unfold suffix10 seq10
  rw [←store10 base s h5 h7]
  exact collect11 base (st10 base s) u v h5 l h6 h17 (by rw [hq];exact congrArg (fun x => x/2025) h14) (g.bank h)
def seq9 (m : Mem) (u v : Nat) : Mem := seq10 (write m 7 Alias29.Alphabet.middle (v/1445/1445/1445/1445/1445%1445)) u v
theorem collect9 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v/1445/1445/1445/1445/1445%1445)) (h14 : (s.getReg .x14).toNat = v/1445/1445/1445/1445/1445/1445) (h : Bank s) :
    (suffix9 base s).mem = seq9 s.mem u v := by
  have g := mem9 base s h5
  have l := load9 base s h h5
  rw [h14] at l
  have hq : (st9 base s).getReg .x14 = rv64_divu (s.getReg .x14) 2025 := divX14 s b9.res base 220 (s.getReg .x14) 2025 rfl rfl
  unfold suffix9 seq9
  rw [←store9 base s h5 h7]
  exact collect10 base (st9 base s) u v h5 l rfl rfl (by rw [hq];exact congrArg (fun x => x/2025) h14) (g.bank h)
def seq8 (m : Mem) (u v : Nat) : Mem := seq9 (write m 6 Alias29.Alphabet.middle (v/1445/1445/1445/1445%1445)) u v
theorem collect8 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v/1445/1445/1445/1445%1445)) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) (hx : Lane (s.getReg .x16) (s.getReg .x14) (v/1445/1445/1445/1445/1445)) (hv : v < 2^96) (h : Bank s) :
    (suffix8 base s).mem = seq8 s.mem u v := by
  have g := mem8 base s h5
  have l := load8 base s h h5 h6 h17
  have h14 := doneLane hx hv
  rw [h14] at l
  have hq : (st8 base s).getReg .x14 = rv64_divu (s.getReg .x14) (s.getReg .x6) := rfl
  rw [h6] at hq
  unfold suffix8 seq8
  rw [←store8 base s h5 h7]
  exact collect9 base (st8 base s) u v h5 l (by rw [hq];exact congrArg (fun x => x/1445) h14) (g.bank h)
def seq7 (m : Mem) (u v : Nat) : Mem := seq8 (write m 5 Alias29.Alphabet.middle (v/1445/1445/1445%1445)) u v
theorem collect7 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v/1445/1445/1445%1445)) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) (hx : Lane (s.getReg .x16) (s.getReg .x14) (v/1445/1445/1445/1445)) (hv : v < 2^96) (h : Bank s) :
    (suffix7 base s).mem = seq7 s.mem u v := by
  have g := mem7 base s h5
  have l := load7 base s h h5 h6 h17
  rw [mdigit hx] at l
  have high : (st7 base s).getReg .x16 = rv64_divu (s.getReg .x16) (s.getReg .x6) := rfl
  have low : (st7 base s).getReg .x14 = rv64_divu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) := rfl
  rw [h6] at high low
  unfold suffix7 seq7
  rw [←store7 base s h5 h7]
  exact collect8 base (st7 base s) u v h5 l h6 h17 (by rw [high,low];exact nextLane hx) hv (g.bank h)
def seq6 (m : Mem) (u v : Nat) : Mem := seq7 (write m 4 Alias29.Alphabet.middle (v/1445/1445%1445)) u v
theorem collect6 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v/1445/1445%1445)) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) (hx : Lane (s.getReg .x16) (s.getReg .x14) (v/1445/1445/1445)) (hv : v < 2^96) (h : Bank s) :
    (suffix6 base s).mem = seq6 s.mem u v := by
  have g := mem6 base s h5
  have l := load6 base s h h5 h6 h17
  rw [mdigit hx] at l
  have high : (st6 base s).getReg .x16 = rv64_divu (s.getReg .x16) (s.getReg .x6) := rfl
  have low : (st6 base s).getReg .x14 = rv64_divu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) := rfl
  rw [h6] at high low
  unfold suffix6 seq6
  rw [←store6 base s h5 h7]
  exact collect7 base (st6 base s) u v h5 l h6 h17 (by rw [high,low];exact nextLane hx) hv (g.bank h)
def seq5 (m : Mem) (u v : Nat) : Mem := seq6 (write m 3 Alias29.Alphabet.middle (v/1445%1445)) u v
theorem collect5 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v/1445%1445)) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) (hx : Lane (s.getReg .x16) (s.getReg .x14) (v/1445/1445)) (hv : v < 2^96) (h : Bank s) :
    (suffix5 base s).mem = seq5 s.mem u v := by
  have g := mem5 base s h5
  have l := load5 base s h h5 h6 h17
  rw [mdigit hx] at l
  have high : (st5 base s).getReg .x16 = rv64_divu (s.getReg .x16) (s.getReg .x6) := rfl
  have low : (st5 base s).getReg .x14 = rv64_divu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) := rfl
  rw [h6] at high low
  unfold suffix5 seq5
  rw [←store5 base s h5 h7]
  exact collect6 base (st5 base s) u v h5 l h6 h17 (by rw [high,low];exact nextLane hx) hv (g.bank h)
def seq4 (m : Mem) (u v : Nat) : Mem := seq5 (write m 2 Alias29.Alphabet.middle (v%1445)) u v
theorem collect4 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.middle (v%1445)) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) (hx : Lane (s.getReg .x16) (s.getReg .x14) (v/1445)) (hv : v < 2^96) (h : Bank s) :
    (suffix4 base s).mem = seq4 s.mem u v := by
  have g := mem4 base s h5
  have l := load4 base s h h5 h6 h17
  rw [mdigit hx] at l
  have high : (st4 base s).getReg .x16 = rv64_divu (s.getReg .x16) (s.getReg .x6) := rfl
  have low : (st4 base s).getReg .x14 = rv64_divu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat))) (s.getReg .x6) := rfl
  rw [h6] at high low
  unfold suffix4 seq4
  rw [←store4 base s h5 h7]
  exact collect5 base (st4 base s) u v h5 l h6 h17 (by rw [high,low];exact nextLane hx) hv (g.bank h)
def seq3 (m : Mem) (u v : Nat) : Mem := seq4 (write m 11 Alias29.Alphabet.guard (u/255/255%255)) u v
theorem collect3 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.guard (u/255/255%255)) (hr : s.getMem 16776328 = radix) (hm : mid s = v) (h : Bank s) :
    (suffix3 base s).mem = seq3 s.mem u v := by
  have g := mem3 base s h5
  have l := load3 base s h h5 hr
  rw [mdigit (initialLane s),hm] at l
  have n := next3 base s h5 hr
  rw [hm] at n
  have hv := midSmall s
  rw [hm] at hv
  unfold suffix3 seq3
  rw [←store3 base s h5 h7]
  exact collect4 base (st3 base s) u v h5 l rfl rfl n hv (g.bank h)
def seq2 (m : Mem) (u v : Nat) : Mem := seq3 (write m 1 Alias29.Alphabet.second (u/255%255)) u v
theorem collect2 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.second (u/255%255)) (h6 : s.getReg .x6 = 255#64) (hr : s.getMem 16776328 = radix) (hm : mid s = v) (h15 : (s.getReg .x15).toNat = u/255/255) (h : Bank s) :
    (suffix2 base s).mem = seq2 s.mem u v := by
  have g := mem2 base s h5
  have l := load2 base s h h5 h6
  rw [h15] at l
  unfold suffix2 seq2
  rw [←store2 base s h5 h7]
  exact collect3 base (st2 base s) u v h5 l (g.rad hr) (g.mid.trans hm) (g.bank h)
def seq1 (m : Mem) (u v : Nat) : Mem := seq2 (write m 0 Alias29.Alphabet.top (u%255)) u v
theorem collect1 (base : Word) (s : MachineState) (u v : Nat)
    (h5 : s.getReg .x5 = 4096#64) (h7 : loaded s Alias29.Alphabet.top (u%255)) (h6 : s.getReg .x6 = 255#64) (h17 : s.getReg .x17 = 16760832#64) (hr : s.getMem 16776328 = radix) (hm : mid s = v) (h15 : (s.getReg .x15).toNat = u/255) (h : Bank s) :
    (suffix1 base s).mem = seq1 s.mem u v := by
  have g := mem1 base s h5
  have l := load1 base s h h5 h6 h17
  rw [h15] at l
  have hq : (st1 base s).getReg .x15 = rv64_divu (s.getReg .x15) (s.getReg .x6) := rfl
  rw [h6] at hq
  unfold suffix1 seq1
  rw [←store1 base s h5 h7]
  exact collect2 base (st1 base s) u v h5 l h6 (g.rad hr) (g.mid.trans hm) (by rw [hq];exact congrArg (fun x => x/255) h15) (g.bank h)
theorem collect (base : Word) (s : MachineState) (h : Bank s) (hr : s.getMem 16776328 = radix) :
    (suffix0 base s).mem = seq1 (st0 base s).mem (front s).toNat (mid s) := by
  have g := mem0 base s
  exact collect1 base (st0 base s) _ _ rfl (load0 base s h) rfl rfl (g.rad hr) g.mid rfl (g.bank h)
#print axioms collect
end Alias29.Images.Fields
