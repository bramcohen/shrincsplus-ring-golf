import MenuChainHash2752

/-! Degree selection, final output stores and execution of the complete owner chain. -/

namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {im : Image}

section

variable {s t : MachineState} {hdr dest : Word} {base d n : Nat} {x : Triple}

def extra (d n : Nat) := if d = n then 3 else 0

/-- The register state does not change while checking and saving a mark. -/
structure Checked (s t : MachineState) (hdr dest : Word) (d n : Nat) (x : Triple) : Prop where
  pc : t.pc = (if n = 0 then 29008 else 28888)
  ports : Ports t hdr
  regs : ∀ r, t.getReg r = s.getReg r
  frame : ∀ z : Word, z.toNat < dest.toNat+24 ∨ dest.toNat+48 ≤ z.toNat →
    t.getMem z = s.getMem z
  mark : load t (dest+24) = if d = n then x else load s (dest+24)

private theorem test (inst : CodeAt im 28712 code) (h : AtDegree s hdr dest base d n x) :
    Steps im s 1 1 (s.setPC (if d = n then 28992 else 29004)) := by
  have ins : fetch im s = some (.base (.BNE .x28 .x29 16)) :=
    (CodeAt.fetch_at inst 69 _ rfl s h.pc).trans rfl
  have eq : serial base n = serial base d ↔ d = n := by
    have := h.degree
    have := h.count
    have := h.bound
    rw [serial, serial, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine Steps.step ins ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x28 .x29 16) rfl, Micro.exec, CmpOp.eval,
    h.pos, h.stop, h.pc, if_congr bne_iff_ne rfl rfl, ite_not, if_congr eq rfl rfl]
  rfl

private theorem route (inst : CodeAt im 28712 code) (pc : t.pc = 29004) (p : t.getReg .x4 = w base)
    (serial' : t.getReg .x28 = serial base n) (hi : n ≤ 7) (bd : base+1792 < 2^32) :
    Steps im t 1 1 (t.setPC (if n = 0 then 29008 else 28888)) := by
  have ins : fetch im t = some (.base (.BLTU .x4 .x28 (-116))) :=
    (CodeAt.fetch_at inst 73 _ rfl t pc).trans rfl
  refine Steps.step ins ?_ (.refl _)
  rw [classify_sound (m := .branch .ltu .x4 .x28 (-116)) rfl, Micro.exec, CmpOp.eval,
    p, serial', pc, serial, BitVec.ult_eq_decide,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  rw [if_congr (show decide (base < base+256*n) = true ↔ n ≠ 0 by
    simp only [decide_eq_true_eq]; omega) rfl rfl, ite_not]
  rfl

theorem degree (inst : CodeAt im 28712 code) (h : AtDegree s hdr dest base d n x) :
    ∃ t, Steps im s (2+extra d n) (2+extra d n) t ∧ Checked s t hdr dest d n x := by
  have first := test inst h
  by_cases same : d = n
  · rw [if_pos same] at first
    let u := s.setPC 28992
    have base' : u.getReg .x30 = dest + 24#64 := h.slot
    have valid : saveMark.res.obligs u := by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, saveMark.res,
        base', BitVec.add_assoc]
      have a := h.record.valid (k := 24) (by decide) (by decide)
      have b := h.record.valid (k := 32) (by decide) (by decide)
      have c := h.record.valid (k := 40) (by decide) (by decide)
      repeat' first | constructor | exact a | exact b | exact c
    have sub : CodeAt im 28992 (part 70 3) := CodeAt.sub inst 70 3 (by decide)
    have write := symRun_sound saveMark sub u rfl valid
    let v := saveMark.res.toState u
    have back := route inst (t := v) rfl h.initial h.pos h.count h.bound
    let z := v.setPC (if n = 0 then 29008 else 28888)
    have regs (i : Reg) : z.getReg i = s.getReg i := by cases i <;> rfl
    have keep (i : Word) (away : i.toNat < dest.toNat+24 ∨ dest.toNat+48 ≤ i.toNat) :
        z.getMem i = s.getMem i := by
      have ne (k : Nat) (lo : 24 ≤ k) (hi : k ≤ 40) : i ≠ dest + w k := by
        intro e
        rw [e, h.record.add (by omega)] at away
        omega
      have ne0 := ne 24 (by decide) (by decide)
      have ne1 := ne 32 (by decide) (by decide)
      have ne2 := ne 40 (by decide) (by decide)
      change v.getMem i = u.getMem i
      apply Result.toState_getMem_frame
      intro kv mem
      simp only [saveMark.res,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> simp only [Addr.eval,E.eval,base',BitVec.add_assoc] <;>
        first | exact ne0 | exact ne1 | exact ne2
    have ports := h.ports.move (rs := []) (t := z) (fun i _ => regs i) (by decide)
      (keep 0x2000#64 (by have := h.apart; simp only [BitVec.reduceToNat]; omega)) (keep 0x2010#64 (by have := h.apart; simp only [BitVec.reduceToNat]; omega))
    rw [extra, if_pos same]
    refine ⟨z, (first.trans write).trans back, rfl, ports, regs, keep, ?_⟩
    rw [if_pos same]
    have lo : u.getReg .x13 = x.lo := h.cur.lo
    have mid : u.getReg .x14 = x.mid := h.cur.mid
    have hi : u.getReg .x15 = x.hi := h.cur.hi
    simp [load,z,v,saveMark.res,memEval,Addr.eval,E.eval,base',lo,mid,hi,
      BitVec.add_assoc]
  · rw [if_neg same] at first
    have back := route inst (t := s.setPC 29004) rfl h.initial h.pos h.count h.bound
    rw [extra, if_neg same]
    refine ⟨_, first.trans back, rfl, ?_, ?_, fun _ _ => rfl, (if_neg same).symm⟩
    · exact ⟨h.ports.radix,h.ports.op,h.ports.src,h.ports.len,h.ports.dst,h.ports.header,h.ports.pad⟩
    · intro r
      cases r <;> rfl

#print axioms degree

end

section

variable {s t : MachineState} {hdr dest : Word} {base d : Nat} {x : Triple}

private theorem link_even {v : Word} (even : v.toNat % 2 = 0) : v &&& ~~~1#64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i = 0
  · subst i
    have low : v.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      simp [even]
    rw [BitVec.getLsbD_and, low, Bool.false_and]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    simp [e]

theorem exit (inst : CodeAt im 28712 code) (h : AtDegree s hdr dest base d 0 x) (chk : Checked s t hdr dest d 0 x) :
    ∃ u, Steps im t 5 5 u ∧ Done s u hdr dest (x, if d = 0 then x else load s (dest+24)) := by
  have pc : t.pc = 29008 := chk.pc
  have out : t.getReg .x22 = dest := (chk.regs _).trans h.out
  have valid : finish.res.obligs t := by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, finish.res, out]
    have a := h.record.valid (k := 0) (by decide) (by decide)
    have b := h.record.valid (k := 8) (by decide) (by decide)
    have c := h.record.valid (k := 16) (by decide) (by decide)
    have e := h.record.valid (k := 56) (by decide) (by decide)
    repeat' first | constructor | exact a | exact b | exact c | exact e
  have sub : CodeAt im 29008 (part 74 5) := CodeAt.sub inst 74 5 (by decide)
  have run := symRun_sound finish sub t pc valid
  let u := finish.res.toState t
  have reg : RegsPreserved clobbered t u := SymState.regsPreserved rfl t _
  have frame (z : Word)
      (away : z.toNat < dest.toNat ∨ dest.toNat+64 ≤ z.toNat ∨
        (dest.toNat+24 ≤ z.toNat ∧ z.toNat < dest.toNat+56)) :
      u.getMem z = t.getMem z := by
    have ne (k : Nat) (lo : k ≤ 16 ∨ k = 56) : z ≠ dest + w k := by
      intro eq
      rw [eq, h.record.add (by omega)] at away
      omega
    apply Result.toState_getMem_frame
    intro kv mem
    simp only [finish.res,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp only [Addr.eval,E.eval,out] <;>
      first | exact ne 0 (by decide) | exact ne 8 (by decide)
            | exact ne 16 (by decide) | exact ne 56 (by decide)
  have ports := chk.ports.move reg (fun _ m => m) (frame 0x2000#64 (by have := h.apart; simp only [BitVec.reduceToNat]; omega))
    (frame 0x2010#64 (by have := h.apart; simp only [BitVec.reduceToNat]; omega))
  have same (k : Nat) (lo : 24 ≤ k) (hi : k < 56) :
      u.getMem (dest + w k) = t.getMem (dest + w k) :=
    frame _ (by rw [h.record.add (by omega)]; omega)
  have links : u.getMem (dest+48) = s.getMem (dest+48) := by
    refine (same 48 (by decide) (by decide)).trans (chk.frame _ ?_)
    rw [h.record.add (by decide)]
    omega
  have radix : t.getReg .x3 = 131#64 := chk.ports.radix
  have lo : t.getReg .x13 = x.lo := (chk.regs _).trans h.cur.lo
  have mid : t.getReg .x14 = x.mid := (chk.regs _).trans h.cur.mid
  have hi : t.getReg .x15 = x.hi := (chk.regs _).trans h.cur.hi
  refine ⟨u, run, ?_, ports, fun r hr => (reg _ hr).trans (chk.regs r), ?_,
    links, ?_, ?_, ?_⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [chk.regs, link_even h.even]
  · intro z _ away
    exact (frame z (by omega)).trans (chk.frame z (by omega))
  · simp [u,finish.res,memEval,Addr.eval,E.eval,out,radix]
  · simp [load,u,finish.res,memEval,Addr.eval,E.eval,out,lo,mid,hi]
  · have eq : load u (dest+24) = load t (dest+24) := by
      simp only [load,BitVec.add_assoc]
      congr 1
      · exact same 24 (by decide) (by decide)
      · exact same 32 (by decide) (by decide)
      · exact same 40 (by decide) (by decide)
    exact eq.trans chk.mark

#print axioms exit

end

section

variable {s t : MachineState} {hdr dest : Word} {base nonce d n : Nat} {x : Triple}

def markCost (d n : Nat) := if d ≤ n then 3 else 0
def steps (d n : Nat) := 7 + 27*n + markCost d n
def ordinary (d n : Nat) := 7 + 29*n + markCost d n

private theorem saved (p : Span dest 64) (sep : 0x2060 ≤ dest.toNat) (g : Scratch s t) :
    load t (dest+24) = load s (dest+24) := by
  have eq (i : Nat) (h : i ≤ 64) : t.getMem (dest+w i) = s.getMem (dest+w i) :=
    g _ (Or.inr (by rw [p.add h]; omega))
  simp only [load, BitVec.add_assoc]
  congr 1
  · exact eq 24 (by decide)
  · exact eq 32 (by decide)
  · exact eq 40 (by decide)

private theorem mark_price (d n : Nat) :
    extra d (n+1) + markCost d n = markCost d (n+1) := by
  unfold extra markCost
  split_ifs <;> omega

/-- Requests following the initial pair, in descending serial order. -/
def unaryQueries (q : Hash) (hdr : Word) (base : Nat) : Nat → Triple → List Query
  | 0, _ => []
  | n+1, x => query hdr (serial base n) x zero ::
      unaryQueries q hdr base n (absorb q hdr (serial base n) x zero)

def queries (q : Hash) (s : MachineState) (hdr : Word) (base nonce : Nat) :=
  firstQuery s hdr base nonce :: unaryQueries q hdr base 7 (initial q s hdr base nonce)

theorem descend (inst : CodeAt im 28712 code) (q : Hash) (h : AtDegree s hdr dest base d n x) :
    ∃ t, Traced im q s (steps d n) n (ordinary d n) t (unaryQueries q hdr base n x) ∧
      Done s t hdr dest ((walk q hdr base d n x).1,
        if d ≤ n then (walk q hdr base d n x).2 else load s (dest+24)) := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨t, run, chk⟩ := degree inst h
    obtain ⟨u, last, done⟩ := exit inst h chk
    have time : 2+extra d 0 + 5 = steps d 0 := by
      unfold extra steps markCost
      split_ifs <;> omega
    refine ⟨u, .steps ((run.trans last).of_eq time ?_), ?_⟩
    · simpa only [steps,ordinary,Nat.mul_zero] using time
    · simpa only [walk, Nat.le_zero] using done
  | succ n ih =>
    obtain ⟨v, save, chk⟩ := degree inst h
    obtain ⟨b, call, cur, scratch, kept⟩ :=
      onward inst q h (t := v) chk.pc chk.ports chk.regs
    obtain ⟨t, rest, done⟩ := ih cur
    have regs : RegsPreserved smallRegs s b := fun r he =>
      (kept r he).trans (chk.regs r)
    have stored := (saved h.record h.apart scratch).trans chk.mark
    have price := mark_price d n
    have same : b.getMem (dest+48) = s.getMem (dest+48) := by
      have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
      have hi := h.apart
      exact (scratch _ (Or.inr (by omega))).trans (chk.frame _ (by omega))
    refine ⟨t, (((Traced.steps save).trans call).trans rest).cost ?_ ?_ ?_,
      done.pc.trans (regs _ (by decide)), done.ports, regs.trans done.regs (by decide)
        (fun _ h => h), ?_, done.links.trans same, done.flag, done.root, ?_⟩
    · unfold steps; omega
    · omega
    · unfold ordinary; omega
    · intro z out away
      exact (done.frame z out away).trans ((scratch z out).trans (chk.frame z (by omega)))
    · rw [done.mark, stored, walk]
      simp only
      split_ifs <;> first | rfl | omega

/-- The fixed-hash path has 243 instructions, 8 one-block HASH calls
and 259 ordinary cycles. The total cycle count is 1299. -/
theorem runAt (inst : CodeAt im 28712 code) (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ t, Traced im q s 243 8 259 t (queries q s hdr base nonce) ∧
      Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨u, first, input, scratch, kept⟩ := start inst q h
  obtain ⟨t, rest, done⟩ := descend inst q input
  rw [if_pos h.degree] at done
  have out : (dest+48).toNat = dest.toNat+48 := h.record.add (k := 48) (by decide)
  refine ⟨t, (first.trans rest).cost ?_ rfl ?_, done.pc.trans (kept _ (by decide)),
    done.ports, kept.trans done.regs (fun _ h => h) (fun _ h => h), ?_,
    done.links.trans (scratch _ (Or.inr (by have := h.apart; omega))), done.flag,
    done.root, done.mark⟩
  · rw [steps,markCost,if_pos h.degree]
  · rw [ordinary,markCost,if_pos h.degree]
  · intro z outside away
    exact (done.frame z outside away).trans (scratch z outside)

theorem run (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ t, Path q s 243 8 259 t ∧ Done s t hdr dest (spec q s hdr base d nonce) := by
  obtain ⟨t, path, done⟩ := runAt code_at q h
  exact ⟨t, path.toPath, done⟩

theorem piece (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ t pair, PaidSign.Piece image q (Eq t) s 8 ∧ Done s t hdr dest pair := by
  obtain ⟨t, path, done⟩ := run q h
  exact ⟨t, _, ⟨259,path.fixed⟩, done⟩

#print axioms runAt
#print axioms run
#print axioms piece

end

end Alias29.U2752.Signer.MenuChain
