import TreeLeafSetup2752

/-! The HT3 group PRF loop. Each request is one 64-byte packet.
The answers are written in request order at 0x4000. -/

namespace Alias29.U2752.TreeLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree Alias29.Images.Dp
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 650000

private def tailCode := (code.drop 34).take 4
abbrev tailBlock.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r12 := (.bin .add (.reg .x12) (.c 32#64)), r20 := (.bin .add (.reg .x20) (.reg .x21)), r22 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0xff8#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem tailBlock : (symRun {} tailCode 4096#64 4) = some tailBlock.res := by rfl

variable {im : Image} {p : Word} {s t : MachineState} {seed : BitVec 128} {g j n : Nat}

/-- Each HASH response occupies four words, least significant first. -/
def Answer (s : MachineState) (j : Nat) (a : BitVec 256) : Prop :=
  ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x4000 + 32*j + 8*i)) = a.extractLsb' (64*i) 64

theorem write_answer (a : BitVec 256) (out : s.getReg .x12 = dst j) (hj : j < 13) :
    Answer (writeHash s a) j a ∧
    ∀ z : Word, (z.toNat < 0x4000 + 32*j ∨ 0x4000 + 32*(j+1) ≤ z.toNat) →
      (writeHash s a).getMem z = s.getMem z := by
  have add8 (k : Nat) : BitVec.ofNat 64 k + 8 = BitVec.ofNat 64 (k + 8) := bv_ofNat_add _ _
  simp only [Answer, writeHash, MachineState.getMem_setPC, MachineState.writeWords, out, dst, add8]
  constructor
  · intro i hi
    have ne {u v : Nat} (hu : u ≤ 0x41a0) (hv : v ≤ 0x41a0) (d : u ≠ v) :
        BitVec.ofNat 64 u ≠ BitVec.ofNat 64 v := ofNat_ne (by omega) (by omega) d
    interval_cases i <;>
      repeat first
        | exact MachineState.getMem_setMem_eq
        | rw [MachineState.getMem_setMem_ne (ne (by omega) (by omega) (by omega))]
  · intro z hz
    have ne (k : Nat) (lo : 0x4000 + 32*j ≤ k) (hi : k < 0x4000 + 32*(j+1)) :
        z ≠ BitVec.ofNat 64 k := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hz
      omega
    repeat rw [MachineState.getMem_setMem_ne (ne _ (by omega) (by omega))]

private def store (s : MachineState) (p : Word) (g j : Nat) :=
  (s.setMem 0x2000 (header g j)).setPC (p+132)

private theorem issue (hc : CodeAt im p code) (c : Calling p s seed g j n) (hj : j < 13) :
    Steps im s 1 1 (store s p g j) ∧
    SimRun im (store s p g j) (hQuery (wirePrfHt 3 0 g j seed)) 1
      (fun t a k => t = writeHash (store s p g j) a ∧ k = ⟨1,130,1,1⟩) := by
  have sd : fetch im s = some (.base (.SD .x10 .x20 0)) :=
    (CodeAt.fetch_at hc 32 _ rfl s c.pc).trans rfl
  have op : ordinaryStep s (.base (.SD .x10 .x20 0)) = some (store s p g j) := by
    rw [classify_sound (m := .store .d .x10 .x20 0#64) rfl, Micro.exec, c.src, c.tag,
      StoreKind.width, if_pos (by decide), StoreKind.write, c.pc, BitVec.add_assoc]
    rfl
  refine ⟨.step sd op (.refl _), SimRun.of_hash ((CodeAt.fetch_at hc 33 _ rfl _ rfl).trans decode_ecall)
    c.zero ?_ ?_⟩
  · apply hashArgumentsValid_of _ 0x2000 (dst j) 1 c.src c.bytes c.out le_rfl (by decide) (by decide)
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      omega
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      unfold MEMORY_BYTES
      omega
  · unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery (store s p g j) 0x2000 1 le_rfl _ c.src c.bytes (by decide) (by decide)
    intro i hi
    have h := c.packet
    interval_cases i
    · rfl
    · exact h.tree
    · exact h.lo
    · exact h.hi
    · exact h.pad₀
    · exact h.pad₁
    · exact h.pad₂
    · exact h.pad₃

def prfClob : List Reg := [.x12, .x20, .x22]

private def Before (p : Word) (s : MachineState) (seed : BitVec 128) (g j n : Nat) : Prop :=
  if n = 0 then s.pc = p + 152 ∧ s.getReg .x12 = dst j else Calling p s seed g j n

private def Frame (s t : MachineState) (j n : Nat) : Prop :=
  ∀ z : Word, z ≠ 0x2000 →
    (z.toNat < 0x4000 + 32*j ∨ 0x4000 + 32*(j+n) ≤ z.toNat) → t.getMem z = s.getMem z

private theorem header_next (g : Nat) (hj : j < 13) :
    header g j + 0x10000000#64 = header g (j+1) := by
  unfold header packHdr0
  rw [show (0x10000000#64 : Word) = BitVec.ofNat 64 (2^28) from rfl, bv_ofNat_add]
  refine congrArg (BitVec.ofNat 64) ?_
  omega

private theorem turn (hc : CodeAt im p code) (c : Calling p s seed g j (n+1)) (hj : j+n < 13) :
    SimRun im s (hQuery (wirePrfHt 3 0 g j seed)) 6 (fun t a k =>
      Before p t seed g (j+1) n ∧ RegsPreserved prfClob s t ∧
      Answer t j a ∧ Frame s t j 1 ∧ k = ⟨6,135,1,1⟩) := by
  obtain ⟨sd, hash⟩ := issue hc c (by omega)
  refine (SimRun.steps_then sd hash).then_steps_var (M := 4) ?_
  rintro u a k ⟨_, ⟨rfl, rfl⟩, -, rfl⟩ -
  let u := writeHash (store s p g j) a
  have pc : u.pc = p + 136 := by
    change p + 132 + 4 = _
    rw [BitVec.add_assoc]; rfl
  have regs (r : Reg) : u.getReg r = s.getReg r := by cases r <;> rfl
  have steps := symRun_reloc tailBlock rfl (CodeAt.sub hc 34 4 (by decide)) u pc trivial
  obtain ⟨ans, mem⟩ := write_answer (s := store s p g j) a c.out (by omega)
  have frame : Frame s u j 1 := fun z hz away =>
    (mem z away).trans (MachineState.getMem_setMem_ne hz)
  have sub : u.getReg .x22 + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
    rw [regs, c.remaining]; exact bv_add_neg_one (by omega)
  have branch : (u.getReg .x22 + 0xffffffffffffffff#64 != 0#64) = true ↔ n ≠ 0 := by
    rw [sub, bne_iff_ne, Ne, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
    rfl
  let t := tailBlock.res.st.toState u (tailBlock.res.pc.eval u + (p + 136 - 4096))
  have out : t.getReg .x12 = dst (j+1) := by
    change u.getReg .x12 + 32#64 = _
    rw [regs, c.out, dst, dst, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (x := 0x4000+32*j)]
  have jump : t.pc = if n = 0 then p + 152 else p + 128 := by
    simp only [t, SymState.toState_pc, tailBlock.res, E.eval, BinOp.eval, CmpOp.eval, branch]
    by_cases eq : n = 0
    · rw [if_neg (not_not.mpr eq), if_pos eq]
      exact bv_reloc_off p 136 4112 152 rfl
    · rw [if_pos eq, if_neg eq]
      exact bv_reloc_off p 136 4088 128 rfl
  have kept : RegsPreserved prfClob s t := fun r hr =>
    (SymState.regsPreserved (st := tailBlock.res.st) (clob := prfClob) rfl u _ r hr).trans (regs r)
  refine ⟨4, 4, t, le_rfl, steps, ?_, kept, ans, frame, rfl⟩
  unfold Before
  split
  · rename_i eq
    exact ⟨jump.trans (if_pos eq), out⟩
  · rename_i ne
    refine ⟨jump.trans (if_neg ne), (kept _ (by decide)).trans c.zero, (kept _ (by decide)).trans c.src,
      (kept _ (by decide)).trans c.bytes, out, ?_, (kept _ (by decide)).trans c.delta, sub, ?_⟩
    · change u.getReg .x20 + u.getReg .x21 = _
      rw [regs, regs, c.tag, c.delta]
      exact header_next g (by omega)
    · have same (z : Word) (lo : 0x2008 ≤ z.toNat) (hi : z.toNat < 0x2040) :
          t.getMem z = s.getMem z := frame z (by rintro rfl; exact absurd lo (by decide)) (by omega)
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := c.packet
      constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

def request (seed : BitVec 128) (g j : Nat) := hQuery (wirePrfHt 3 0 g j seed)

private structure Collected (p : Word) (s t : MachineState) (j n : Nat)
    (as : List (BitVec 256)) (k : ExecCost) : Prop where
  pc : t.pc = p + 152
  out : t.getReg .x12 = dst (j+n)
  regs : RegsPreserved prfClob s t
  length : as.length = n
  data : ∀ l < n, Answer t (j+l) (as.getD l 0)
  frame : Frame s t j n
  cost : k = ⟨6*n, 135*n, n, n⟩

/-- Recurse on the outstanding calls. Each suffix leaves the four words
of the current answer untouched. -/
private theorem collect (hc : CodeAt im p code) (c : Before p s seed g j n) (hj : j+n ≤ 13) :
    SimRun im s (seqM (request seed g) n j) (6*n) (fun t as k => Collected p s t j n as k) := by
  induction n generalizing j s with
  | zero =>
    rw [Before, if_pos rfl] at c
    rw [seqM]
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (by decide) ?_
    rintro t as k ⟨rfl, rfl, rfl⟩ -
    exact ⟨c.1, c.2, RegsPreserved.refl _ _, rfl, fun _ h => by omega, fun _ _ _ => rfl, rfl⟩
  | succ n ih =>
    rw [Before, if_neg (by omega)] at c
    have h := (turn hc c (by omega)).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (request seed g) n (j+1))
      (m₂ := 6*n)
      (P₂ := fun u a _ t bs k => ∃ as, Collected p u t (j+1) n as k ∧ bs = a :: as)
      (fun u a _ pre _ => (ih pre.1 (by omega)).map (fun as => a :: as))
    rw [seqM]
    simp only [map_eq_bind_pure_comp, Function.comp_def] at h
    refine h.conseq (by omega) ?_
    rintro t as k ⟨u, a, _, k', ⟨-, r, ans, frame, rfl⟩, -, ⟨bs, rest, rfl⟩, -, rfl⟩ -
    refine ⟨rest.pc, ?_, r.trans rest.regs (fun _ h => h) (fun _ h => h),
      by rw [List.length_cons, rest.length], ?_, ?_, ?_⟩
    · rw [rest.out, show j+1+n = j+(n+1) by omega]
    · rintro (_|l) hl
      · intro i hi
        refine (rest.frame _ ?_ ?_).trans (ans i hi)
        · have neq : BitVec.ofNat 64 (0x4000 + 32*(j+0) + 8*i) ≠ BitVec.ofNat 64 0x2000 :=
            ofNat_ne (by omega) (by omega) (by omega)
          exact neq
        · rw [bv_ofNat_toNat_of_lt (by omega)]
          omega
      · rw [List.getD_cons_succ, show j+(l+1) = j+1+l by omega]
        exact rest.data l (by omega)
    · intro z hz away
      exact (rest.frame z hz (by omega)).trans (frame z hz (by omega))
    · rw [rest.cost]
      simp only [ExecCost.add, ExecCost.mk.injEq]
      omega


private def initCode := (code.drop 38).take 8
abbrev initBlock.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x5000#64), r17 := (.c 0#64), r18 := (.c 0#64), r19 := (.c 0x100000000#64), r29 := (.c 0x4000#64), r30 := (.bin .add (.bin .sll (.reg .x7) (.c 1#64)) (.c 1#64)) }, [], []⟩, (.c 0x1020#64), .fuel, 8, 8⟩
theorem initBlock : (symRun {} initCode 4096#64 8) = some initBlock.res := by rfl

def calls (g : Nat) := size g + 1

def queries (seed : BitVec 128) (g : Nat) := seqM (request seed g) (calls g) 0

/-- State at the first long-division instruction, before the accumulator
is cleared. The x12 pointer is one past all words of the last answer. -/
structure Coefficients (p : Word) (t : MachineState) (g : Nat)
    (as : List (BitVec 256)) : Prop where
  pc : t.pc = p + 184
  triples : t.getReg .x3 = BitVec.ofNat 64 (0x80000 + 72*(12*g))
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g)
  zero : t.getReg .x5 = 0
  leaves : t.getReg .x7 = BitVec.ofNat 64 (size g)
  coefs : t.getReg .x8 = 0x5000
  src : t.getReg .x10 = 0x2000
  bytes : t.getReg .x11 = 64
  stop : t.getReg .x12 = dst (calls g)
  middle : t.getReg .x17 = 0
  high : t.getReg .x18 = 0
  radix : t.getReg .x19 = 0x100000000
  divisor : t.getReg .x26 = 131
  position : t.getReg .x27 = 0
  answers : t.getReg .x29 = 0x4000
  digits : t.getReg .x30 = BitVec.ofNat 64 (2*size g + 1)
  tree : t.getMem 0x2008 = 0
  length : as.length = calls g
  data : ∀ i < calls g, Answer t i (as.getD i 0)

/-- Scratch is confined to one request and the answer array for this group. -/
structure Preserved (s t : MachineState) (g : Nat) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
    (a.toNat < 0x4000 ∨ 0x4000 + 32*calls g ≤ a.toNat) → t.getMem a = s.getMem a

def groupCost (g : Nat) : ExecCost :=
  ⟨32 + capStep g + 6*calls g, 38 + capStep g + 135*calls g, calls g, calls g⟩

/-- Repeatable from each group head, including the last short group. -/
theorem run_group (hc : CodeAt im p code) (ready : Ready p s g) (hg : g < 35)
    (sk : Seed s seed) :
    SimRun im s (queries seed g) (groupCost g).steps (fun t as k =>
      Coefficients p t g as ∧ Preserved s t g ∧ k = groupCost g) := by
  obtain ⟨u, setup, prepared⟩ := setup_run hc ready hg sk
  have before : Before p u seed g 0 (calls g) := prepared.call
  have all := collect hc before (by unfold calls size; omega)
  refine ((SimRun.steps_then setup all).then_steps_var (M := 8) (Q := fun t as k =>
      Coefficients p t g as ∧ Preserved s t g ∧ k = groupCost g) ?_).conseq
      (by simp only [groupCost]; omega) (fun _ _ _ h _ => h)
  rintro v as k ⟨_, result, -, rfl⟩ -
  have init := symRun_reloc initBlock rfl (CodeAt.sub hc 38 8 (by decide)) v result.pc trivial
  have x7 := (result.regs .x7 (by decide)).trans prepared.length
  have regs : RegsPreserved setupClob s v :=
    prepared.regs.trans result.regs (fun _ h => h) (by decide)
  have tree : v.getMem 0x2008 = 0 :=
    (result.frame _ (by decide) (Or.inl (by decide))).trans prepared.call.packet.tree
  have stop := result.out
  rw [Nat.zero_add] at stop
  have data := result.data
  simp only [Nat.zero_add] at data
  refine ⟨8, 8, _, le_rfl, init, ⟨bv_reloc_off p _ _ _ (by simp [initBlock.res, E.eval]),
    (regs .x3 (by decide)).trans ready.dst, (regs .x4 (by decide)).trans ready.leaf,
    (regs .x5 (by decide)).trans ready.zero, x7, rfl,
    (regs .x10 (by decide)).trans ready.src, (regs .x11 (by decide)).trans ready.bytes,
    stop, rfl, rfl, rfl, (regs .x26 (by decide)).trans ready.divisor,
    (result.regs .x27 (by decide)).trans prepared.position, rfl, ?_, tree, result.length, data⟩,
    ⟨regs .x1 (by decide), regs .x2 (by decide), ?_⟩, ?_⟩
  · change (v.getReg .x7 <<< (1 : Nat)) + 1#64 = _
    rw [x7, bv_shl_ofNat_eq _ _ (by decide) (by unfold size; omega),
      Nat.mul_comm, show 2 ^ 1 = 2 by decide, bv_ofNat_add]
  · intro a lo hi
    refine (result.frame a ?_ ?_).trans (prepared.mem a (by omega))
    · rintro rfl
      exact absurd lo (by decide)
    · simpa using hi
  · rw [result.cost]
    simp only [groupCost, ExecCost.add, ExecCost.mk.injEq]
    omega

/-- The prologue, all thirteen PRF calls for the first twelve leaves,
and coefficient initialization. The seed comes from the two key words. -/
theorem run (hc : CodeAt im p code) (pc : s.pc = p) (tree : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    SimRun im s (queries seed 0) 118 (fun t as k =>
      Coefficients p t 0 as ∧ Preserved s t 0 ∧ k = ⟨118,1801,13,13⟩) := by
  obtain ⟨u, first, ready, regs, mem⟩ := start hc pc tree
  have sk : Seed u seed := Seed.of_words (by rw [mem _ (by decide), mem _ (by decide), key])
  refine (SimRun.steps_then first (run_group hc ready (by decide) sk)).conseq (by decide) ?_
  rintro t as k ⟨_, ⟨done, keep, rfl⟩, -, rfl⟩ -
  refine ⟨done, ⟨keep.link.trans (regs _ (by decide)), keep.stack.trans (regs _ (by decide)), ?_⟩, rfl⟩
  intro a lo hi
  exact (keep.frame a lo hi).trans (mem _ (by rintro rfl; exact absurd lo (by decide)))

theorem keygen (pc : s.pc = 5956) (tree : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    SimRun Keygen.Image2752.image s (queries seed 0) 118 (fun t as k =>
      Coefficients 5956 t 0 as ∧ Preserved s t 0 ∧ k = ⟨118,1801,13,13⟩) :=
  run keygen_at pc tree key

theorem signer (pc : s.pc = 24068) (tree : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    SimRun Signer.image s (queries seed 0) 118 (fun t as k =>
      Coefficients 24068 t 0 as ∧ Preserved s t 0 ∧ k = ⟨118,1801,13,13⟩) :=
  run signer_at pc tree key

#print axioms run_group
#print axioms keygen
#print axioms signer

end Alias29.U2752.TreeLeaf
