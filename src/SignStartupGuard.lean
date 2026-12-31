import SignStartInvariant

/-! §3.7. A signing guard for the reference startup and retry layouts.

The concrete image modules are excluded. This file takes the memory and
register projections of Pass, Loaded and the symbolic startup blocks.
It isolates the additional fact needed at the top-tree return. The
retained plan supplies it in Retain.Present.sp. Picked.At alone says
nothing about x2. -/

namespace Alias29.Images.StartupGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {s u t z : MachineState} {sk : SecretKey} {msg : Message}
  {top : MachineState → Prop}

/-- Four little-endian words in each of the two input buffers. -/
structure Inputs (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  key : ∀ i < 4, s.getMem (BitVec.ofNat 64 (8*i)) = sk.extractLsb' (64*i) 64
  message : ∀ i < 4, s.getMem (BitVec.ofNat 64 (48+8*i)) = msg.extractLsb' (64*i) 64

theorem words (src : Word) (hal : src.toNat % 8 = 0) (fits : src.toNat + 32 < 2^64)
    {x : BitVec 256} (read : readBuffer s src.toNat 32 = x) (i : Nat) (hi : i < 4) :
    s.getMem (src + BitVec.ofNat 64 (8*i)) = x.extractLsb' (64*i) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [← read]
  have hlt : (64*i+k) % 8 < 8 := by omega
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD _ _ _ _ (by omega), show (64*i+k)/8 = 8*i + k/8 by omega,
    getByte_aligned_eq s src hal i (k/8) (by omega) (by omega), extractByte_getLsbD]
  simp only [hlt, decide_true, Bool.true_and, show k/8*8+(64*i+k)%8 = k by omega]

theorem inputs (key : readBuffer s 0 32 = sk) (message : readBuffer s 48 32 = msg) :
    Inputs sk msg s := by
  constructor
  · intro i hi
    simpa only [BitVec.zero_add] using words (s := s) 0#64 (by decide) (by decide) key i hi
  · intro i hi
    rw [BitVec.ofNat_add]
    exact words (s := s) 48 (by decide) (by decide) message i hi

/-- Both the reference and the 2,752 layout place the key at 0 and the
message at 48. Use the loader to get the words for any signing image
with those offsets and the stated layout and size bounds. -/
theorem initial_inputs (sub : Submission) (sk : SecretKey) (msg : Message)
    (key : sub.layout.secretKey = 0) (message : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES) :
    Inputs sk msg (initialState sub .sign (sk,msg)) := by
  have decode (u : MachineState) (h : SignStart sub (sk,msg) u) : Inputs sk msg u := by
    have k := h.secretKey
    have m := h.message
    rw [key] at k
    rw [message] at m
    exact inputs (s := u) k m
  exact decode _ (signStart_initialState sub (sk,msg) valid small (by rw [key, message]; decide))

theorem Inputs.move (h : Inputs sk msg s)
    (low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a) : Inputs sk msg t := by
  constructor
  · intro i hi
    rw [low _ (by rw [BitVec.toNat_ofNat]; omega), h.key i hi]
  · intro i hi
    rw [low _ (by rw [BitVec.toNat_ofNat]; omega), h.message i hi]

/-- The two ranges are Tree.Cells and Retain.Same 412. The cache ends
at SparseAt.addr 412 0 0. Neither range includes the retry masks. -/
structure Retained (s t : MachineState) : Prop where
  cells : ∀ a : Word, 327680 ≤ a.toNat → a.toNat < 393216 → t.getMem a = s.getMem a
  cache : ∀ a : Word, 0xde0000 ≤ a.toNat → a.toNat < 0xfcfb00 → t.getMem a = s.getMem a

/-- Keep the actual top witness and the memory it provided. Scratch,
masks and all registers except x2 may change. -/
structure Guard (sk : SecretKey) (msg : Message) (top : MachineState → Prop)
    (s : MachineState) : Prop where
  input : Inputs sk msg s
  sp : s.getReg .x2 = 0xff6000#64
  kept : ∃ u, top u ∧ Retained u s

/-- The exact seed and stack conditions of Pre.Inputs (Tree.seed128 sk). -/
theorem Guard.inputs (h : Guard sk msg top s) :
    (s.getMem 16 = (sk.extractLsb' 128 128).extractLsb' 0 64 ∧
     s.getMem 24 = (sk.extractLsb' 128 128).extractLsb' 64 64) ∧
    ((s.getReg .x2).toNat % 8 = 0 ∧ 0xdd3000 + 320 ≤ (s.getReg .x2).toNat ∧
      (s.getReg .x2).toNat ≤ MEMORY_BYTES) ∧ (s.getReg .x2).toNat ≤ 0xffe7f0 := by
  refine ⟨⟨(h.input.key 2 (by decide)).trans ?_, (h.input.key 3 (by decide)).trans ?_⟩,
    by rw [h.sp]; decide, by rw [h.sp]; decide⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, show 0+i < 128 by omega,
      show 64+i < 128 by omega, decide_true, Bool.true_and]
    congr 1
    omega

theorem Guard.move (h : Guard sk msg top s) (sp : t.getReg .x2 = s.getReg .x2)
    (low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a)
    (saved : Retained s t) : Guard sk msg top t := by
  obtain ⟨old, ctx, prev⟩ := h.kept
  exact ⟨h.input.move low, sp.trans h.sp, old, ctx,
    fun a l r => (saved.cells a l r).trans (prev.cells a l r),
    fun a l r => (saved.cache a l r).trans (prev.cache a l r)⟩

/-- Loop.Recover for this guard is equivalent to checking it once at
the miss. The retry handler may rewrite its entire mask interval. -/
theorem recover_iff :
    (∀ z : MachineState, z.getReg .x2 = s.getReg .x2 →
      (∀ a : Word, (a.toNat < 393216 ∨ 423680 ≤ a.toNat) → z.getMem a = s.getMem a) →
      Guard sk msg top z) ↔ Guard sk msg top s := by
  refine ⟨fun recover => recover s rfl (fun _ _ => rfl), fun h t sp clean => ?_⟩
  exact h.move sp (fun a ha => clean a (.inl (by omega)))
    ⟨fun a _ hi => clean a (.inl hi), fun a lo _ => clean a (.inr (by omega))⟩

/-- Carry the guard from the loop head through Caller.Same and
Caller.Signed to the entry of the paid attempt. -/
theorem Guard.at_attempt (h : Guard sk msg top s)
    (lo : ∀ a : Word, a.toNat < 4096 → z.getMem a = s.getMem a)
    (hi : ∀ a : Word, 4192 ≤ a.toNat → z.getMem a = s.getMem a)
    (sp : z.getReg .x2 = s.getReg .x2) (sp' : t.getReg .x2 = z.getReg .x2)
    (outside : ∀ a : Word, (a.toNat < 4096 ∨ (4384 ≤ a.toNat ∧ a.toNat < 5120) ∨
      5168 ≤ a.toNat) → t.getMem a = z.getMem a) : Guard sk msg top t := by
  have high (a : Word) (ha : 5168 ≤ a.toNat) :=
    (outside a (.inr (.inr ha))).trans (hi a (by omega))
  exact h.move (sp'.trans sp)
    (fun a ha => (outside a (.inl (by omega))).trans (lo a (by omega)))
    ⟨fun a l _ => high a (by omega), fun a l _ => high a (by omega)⟩

/-- The symbolic results of b10, b49 and b70 from Alias29StartBlocks.
Only these four projections need checking against the actual blocks. -/
structure Blocks where
  branch : Result
  before : Result
  after : Result
  branchSP : branch.st.regs.r2 = .reg .x2
  branchMem : branch.st.mem = []
  beforeSP : before.st.regs.r2 = .reg .x2
  afterSP : after.st.regs.r2 = .reg .x2

def Blocks.done (b : Blocks) (t : MachineState) (a : BitVec 256) :=
  b.after.toState (writeHash (b.before.toState t) a)

theorem Blocks.done_sp (b : Blocks) (t : MachineState) (a : BitVec 256) :
    (b.done t a).getReg .x2 = t.getReg .x2 := by
  simp only [Blocks.done, Result.toState_getReg, RegFile.get, b.afterSP, E.eval,
    writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords, b.beforeSP]

/-- After projecting Pass.keepMem and Loaded.sp/frame, Startup.outside
is the salt memory fact. The stack pointer at the top-tree return is
necessary and sufficient for this guard for *every* salt answer. -/
theorem guard_iff (b : Blocks) (initial : Inputs sk msg s)
    (pass : ∀ a : Word, (a.toNat < 80 ∨ (65536 ≤ a.toNat ∧ a.toNat < 262144) ∨
      (393216 ≤ a.toNat ∧ a.toNat < 423680) ∨ 16736256-8 ≤ a.toNat) → u.getMem a = s.getMem a)
    (tree : top u)
    (sp : t.getReg .x2 = (b.branch.toState u).getReg .x2)
    (frame : ∀ a : Word, (a.toNat < 4992 ∨ 5040 ≤ a.toNat) →
      (a.toNat < 65536 ∨ 262144 ≤ a.toNat) → t.getMem a = (b.branch.toState u).getMem a)
    (outside : ∀ (a : BitVec 256) (z : Word), (z.toNat < 4096 ∨ 4192 ≤ z.toNat) →
      (b.done t a).getMem z = t.getMem z) :
    (∀ a : BitVec 256, Guard sk msg top (b.done t a)) ↔ u.getReg .x2 = 0xff6000#64 := by
  have ptr (a : BitVec 256) : (b.done t a).getReg .x2 = u.getReg .x2 := by
    rw [b.done_sp, sp, Result.toState_getReg, RegFile.get, b.branchSP]
    rfl
  refine ⟨fun h => (ptr 0).symm.trans (h 0).sp, fun h a => ?_⟩
  have keep (z : Word) (hz : z.toNat < 80 ∨ 262144 ≤ z.toNat) :
      (b.done t a).getMem z = u.getMem z := by
    rw [outside _ _ (by omega), frame _ (by omega) (by omega)]
    apply Result.toState_getMem_frame
    simp [b.branchMem]
  exact ⟨initial.move (fun z hz => (keep z (.inl hz)).trans (pass z (.inl hz))),
    (ptr a).trans h, u, tree, fun z l _ => keep z (by omega), fun z l _ => keep z (by omega)⟩

#print axioms Blocks.done_sp
#print axioms guard_iff
#print axioms words
#print axioms inputs
#print axioms initial_inputs
#print axioms Inputs.move
#print axioms Guard.inputs
#print axioms Guard.move
#print axioms recover_iff
#print axioms Guard.at_attempt
end Alias29.Images.StartupGuard

-- rss41001
