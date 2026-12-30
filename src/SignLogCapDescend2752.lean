import SignLogCapView2752
import SignLogCapRun2752
import SignLogHeadSeek2752
import SignLogCapWindow2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Induction". The descend
cut of the capped HT2 search: a seek at an inner frame with no saved
cursor either misses (the frame is full) or seeks the demanded child,
with memory and both potentials unchanged. Also the facts every cut
needs: the views read memory only, and frame words decode to frame
addresses. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity)
open TopSeek (word loc Kept field)
open Tree (used demand cursor slot)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {l : Layer} {s t : MachineState} {p q j : Nat} {b : Bool}

/-! ### The views read memory only -/

section congr
variable (e : t.mem = s.mem)
include e

theorem getMem_congr : t.getMem = s.getMem := funext fun _ => congrFun e _

theorem getWord32_congr : t.getWord32 = s.getWord32 := by
  funext a
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, getMem_congr e]

theorem word_congr : word t = word s := by
  funext x off
  unfold word
  rw [getMem_congr e]

theorem used_congr : used l t = used l s := by
  funext j
  unfold used
  rw [word_congr e]

theorem demand_congr : demand t = demand s := by
  funext j
  unfold demand
  rw [word_congr e]

theorem cursor_congr : cursor t = cursor s := by
  funext j
  unfold cursor
  rw [word_congr e]

theorem count_congr : Signer.Scan.Stores.UpperOffer.count t = Signer.Scan.Stores.UpperOffer.count s := by
  unfold Signer.Scan.Stores.UpperOffer.count
  rw [getWord32_congr e]

theorem ordinary_congr : Tree.ordinary l t = Tree.ordinary l s := by
  unfold Tree.ordinary Tree.free Tree.partners Tree.done Tree.twinsLeft Tree.appends Tree.slots
  rw [used_congr e, demand_congr e, cursor_congr e, count_congr e]

theorem blocks_congr : Tree.blocks l t = Tree.blocks l s := by
  unfold Tree.blocks Tree.free
  rw [used_congr e]

theorem Path.congr : ∀ {q}, Path s q → Path t q
  | _, .root => .root
  | _, .down q two c d p => .down q two (by rw [cursor_congr e]; exact c)
      (by rw [demand_congr e]; exact d) (p.congr)

theorem Inv.congr (i : Inv l p b s) (r : Regs t) : Inv l p b t := by
  have hg := getWord32_congr e
  have hm := getMem_congr e
  refine ⟨r, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j two hj => ?_,
    fun j two hj => ?_, i.root.mem (i.filled 2 (frame_two l).1).room (i.filled 3 (frame_two l).2).room e⟩
  · obtain ⟨a, c, d, f, g, k, m⟩ := i.fixed j hj
    exact ⟨by rw [hg]; exact a, by rw [hg]; exact c, by rw [hg]; exact d, by rw [hg]; exact f,
      by rw [hg]; exact g, by rw [hm]; exact k, fun x => by rw [hg]; exact m x⟩
  · obtain ⟨a, c⟩ := i.filled j hj
    exact ⟨by rw [hg, used_congr e]; exact a, by rw [used_congr e]; exact c⟩
  · have c := i.counts j hj
    unfold Counts at c ⊢
    rw [used_congr e, demand_congr e, cursor_congr e]
    exact c
  · have c := i.saved j two hj
    unfold Saved at c ⊢
    rw [demand_congr e, cursor_congr e]
    exact c
  · have c := i.links j two hj
    unfold Links Rec at c ⊢
    rw [used_congr e, word_congr e]
    exact c

end congr

theorem Regs.kept (r : Regs s) (k : Kept s t) : Regs t :=
  ⟨(k.regs .x3 (by decide)).trans r.ctrl, (k.regs .x6 (by decide)).trans r.root,
    (k.regs .x7 (by decide)).trans r.mode, (k.regs .x27 (by decide)).trans r.modulus,
    (k.regs .x28 (by decide)).trans r.store, (k.regs .x10 (by decide)).trans r.buffer,
    (k.regs .x12 (by decide)).trans r.input, (k.regs .x11 (by decide)).trans r.length,
    (k.regs .x5 (by decide)).trans r.hash⟩

/-! ### Frame addresses -/

theorem frame_span (hj : j < 1984) : TopSeek.Span (addr j) 64 :=
  ⟨aligned hj rfl, by rw [addr_nat (Nat.le_of_lt hj)]; unfold base; simp only [MEMORY_BYTES]; omega⟩

theorem frame_ne (hp : p < 1984) (hq : q < 1984) (ne : p ≠ q) : addr p ≠ addr q := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [addr_nat (Nat.le_of_lt hp), addr_nat (Nat.le_of_lt hq)] at this
  unfold base at this
  omega

/-- The left word of an inner frame, read at x4, is the frame of its first child. -/
theorem left_field (fx : Fixed l q s) (inner : Inner l q) (x4 : s.getReg .x4 = addr q) :
    field s 16 = addr (2*q) := by
  have bound := count_le l
  have hq : q < 1984 := by unfold Inner at inner; omega
  have lt : q < count l / 2 := inner.2
  rw [field, x4, TopSeek.word_eq_getWord32 (aligned hq rfl), fx.left, if_pos lt]
  apply BitVec.eq_of_toNat_eq
  have k : (0x92000 : Word).toNat = 0x92000 := rfl
  simp only [addr, base, w, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, k]
  omega

/-- The frame a seek at q draws: its demanded child. -/
theorem draw_field (fx : Fixed l q s) (inner : Inner l q) (x4 : s.getReg .x4 = addr q) :
    TopSeek.draw s = addr (2*q + demand s q % 2) := by
  have bound := count_le l
  have hq : q < 1984 := by unfold Inner at inner; omega
  rw [TopSeek.draw, left_field fx inner x4, TopSeek.offset, TopSeek.side]
  have d : (field s 24).toNat = demand s q := by rw [field, x4]; rfl
  apply BitVec.eq_of_toNat_eq
  have h1 : (field s 24 &&& 1).toNat = demand s q % 2 := by
    rw [BitVec.toNat_and, d]
    simp [Nat.and_one_is_mod]
  simp only [addr, base, w, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1,
    Nat.shiftLeft_eq]
  have : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-! ### The seek code on the window -/

open SignerLog.Scan.Offers (W Run engine_W ht2Code lift_span span_here transfer_trans arrive)

theorem seek_W : CodeAt W 0x4f2c (LogHeap.Seek.words .ht2) := by
  have a := CodeAt.sub engine_W 0 65 (by decide)
  rw [show (ht2Code.drop 0).take 65 = LogHeap.Seek.words .ht2 by decide] at a
  exact a

theorem seek_site : (CodeAt W 0x4f2c (LogHeap.Seek.words .ht0) ∧ (0x4f2c : Word) = 0x3954) ∨
    ((0x4f2c : Word) ≠ 0x3954 ∧ LogHeap.Seek.Window W 0x4f2c ∧
      CodeAt W (loc 0x4f2c 1) (LowerSeek.slice 1 3)) :=
  .inr ⟨by decide, ⟨.ht2, seek_W⟩, CodeAt.sub seek_W 1 3 (by decide)⟩

/-! ### Runs that keep memory -/

variable {h : Hash}

theorem transfer_kept (k : Kept s t) : Signer.Scan.Attached.Route.LowerCall.Transfer s t :=
  ⟨k.regs .x2 (by decide), congrFun k.mem _, congrFun k.mem _, fun _ _ => congrFun k.mem _⟩

theorem pad_kept (k : Kept s t) : SignerLog.Scan.Offers.pad t = SignerLog.Scan.Offers.pad s := by
  unfold SignerLog.Scan.Offers.pad
  rw [show t.getMem 0x18f8 = s.getMem 0x18f8 from congrFun k.mem _]

/-- A window run that keeps the registers outside the seek scratch and all
of memory is a search run with no blocks. -/
theorem run_kept {n c : Nat} (run : Steps W s n c t) (k : Kept s t) : Run h .ht2 s t 0 c :=
  ⟨(lift_span run span_here).weaken (Nat.le_refl _) (by omega) (by omega),
    transfer_kept k, pad_kept k, ⟨_, arrive run⟩⟩

/-- The engine at its real address in the signer image. -/
theorem engine_image : CodeAt SignerLog.image 0x4f2c ht2Code := by
  have e : (SignerLog.Scan.Offers.window.drop 1398).take 259 = ht2Code := by decide
  have a := CodeAt.sub SignerLog.Scan.Offers.window_at 1398 259
    (SignerLog.Scan.Offers.window_length ▸ (by decide))
  rw [e] at a
  exact a

theorem loc_nat {i : Nat} (hi : i < 259) : (loc 0x4f2c i).toNat = 0x4f2c + 4*i := by
  unfold loc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4*i) (by omega)]
  exact Nat.mod_eq_of_lt (by change 0x4f2c + 4*i < 2^64; omega)

/-- A hash call of the engine is a search run of one block. -/
theorem run_hash {i : Nat} (hi : i < 259) (pc : s.pc = loc 0x4f2c i)
    (word : ht2Code[i]? = some 0x00000073) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (len : s.getReg .x11 = 64)
    (inp : s.getReg .x12 = 0x2040) :
    Run h .ht2 s (writeHash s (h (hashInput s))) 1 0 := by
  have op : fetch SignerLog.image s = some (.base .ECALL) :=
    (CodeAt.fetch_at engine_image i _ word s pc).trans rfl
  have pn := loc_nat hi
  have lo : (0x3954 : Word).toNat ≤ s.pc.toNat := by
    rw [pc, pn]; change 0x3954 ≤ _; omega
  have up : s.pc.toNat < (0x3954 : Word).toNat + 4 * SignerLog.Scan.Offers.window.length := by
    rw [pc, pn, SignerLog.Scan.Offers.window_length]; change _ < 0x3954 + 4*1657; omega
  have one : (hashInput s).blocks = 1 := CapEngine.hash_blocks len
  have fixed : FixedSegment SignerLog.image h (fun w => w = writeHash s (h (hashInput s))) s
      ((hashInput s).blocks + 0) 0 :=
    .hash op mode valid (.next rfl)
  rw [one] at fixed
  refine ⟨⟨fixed, 1, [hashInput s], Signer.Scan.TargetStages.Issue.Prefix.hash (SignerLog.Scan.Offers.clear .ht2 s lo up)
      op mode valid, Signer.Scan.TargetStages.Issue.TracePrefix.hash (SignerLog.Scan.Offers.clear .ht2 s lo up) op mode valid,
      le_rfl⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_, ⟨1, Signer.Scan.TargetStages.Issue.Prefix.hash
      (SignerLog.Scan.Offers.clear_boundary s lo up) op mode valid⟩⟩
  · exact CapEngine.hash_frame inp _ _ (by unfold CapEngine.Outside; decide)
  · exact CapEngine.hash_frame inp _ _ (by unfold CapEngine.Outside; decide)
  · intro x hx
    apply CapEngine.hash_frame inp
    unfold CapEngine.Outside
    unfold Signer.Scan.Attached.Route.LowerCall.Safe at hx
    rcases hx with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | a <;> omega
  · unfold SignerLog.Scan.Offers.pad
    rw [CapEngine.hash_frame inp _ _ (by unfold CapEngine.Outside; decide)]

/-! ### The descend cut -/

/-- A miss: the search stops at the parent's give-up word. -/
structure Miss (l : Layer) (t : MachineState) : Prop where
  pc : t.pc = (Signer.Scan.Attached.Route.LowerCall.parent l).pc 55
  regs : Regs t

theorem Inv.repoint {p' : Nat} (i : Inv l p false s) : Inv l p' false s :=
  ⟨i.regs, i.fixed, i.filled, i.counts, i.saved, i.links, i.root⟩

/-- Word 175 jumps to the give-up word 0x5414. -/
theorem to_miss (pc : s.pc = loc 0x4f2c 175) :
    ∃ t, Steps W s 1 1 t ∧ t.pc = (Signer.Scan.Attached.Route.LowerCall.parent .ht2).pc 55 ∧
      Kept s t := by
  have run := CapEngine.segment engine_W (by decide) CapEngine.toMiss
    (by decide) (by decide) pc trivial
  exact ⟨_, run, (dest (x := 0x122c) rfl (by decide)).trans (by decide), TopSeek.kept rfl rfl⟩

theorem descend (seek : Seek .ht2 q s) (inner : Inner .ht2 q) (fresh : cursor s q = 0) :
    ∃ t o, Run h .ht2 s t 0 o ∧
      ((Miss .ht2 t ∧ o ≤ 5) ∨
       (o ≤ 18 ∧ Seek .ht2 (2*q + demand s q % 2) t ∧
         Tree.ordinary .ht2 t = Tree.ordinary .ht2 s ∧ Tree.blocks .ht2 t = Tree.blocks .ht2 s)) := by
  have bound := count_le .ht2
  have hq : q < 1984 := by unfold Inner at inner; omega
  have hc : 2*q + 1 < count .ht2 := by unfold Inner at inner; omega
  have span := frame_span hq
  have x4 := seek.frame
  have fx := seek.inv.fixed q ⟨inner.1, by omega⟩
  obtain ⟨a, r1, p1, x4a, ka⟩ := LogHeap.Seek.seek seek_site (by rw [seek.pc]; rfl)
    (by rw [x4]; exact span)
  have notTip : TopSeek.tip s = false := by
    rw [TopSeek.tip, left_field fx inner x4]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have := congrArg BitVec.toNat e
    rw [addr_nat (by omega)] at this
    unfold base at this
    simp at this
  have regsA := seek.inv.regs.kept ka
  by_cases miss : TopSeek.root s = false ∧ TopSeek.full s = true
  · have at175 : a.pc = loc 0x4f2c 175 := by
      rw [p1, LowerSeek.seekPC, if_neg (by simp [miss.1]), if_pos miss.2]
      rfl
    obtain ⟨t, r2, p2, k2⟩ := to_miss at175
    have cost : TopSeek.seekCost s = 4 := by
      rw [TopSeek.seekCost, if_neg (by simp [miss.1]), if_pos miss.2]
    refine ⟨t, _, run_kept (r1.trans r2) (ka.trans k2), Or.inl ⟨⟨p2, regsA.kept k2⟩, by omega⟩⟩
  have at6 : a.pc = loc 0x4f2c 6 := by
    rw [p1, LowerSeek.seekPC]
    by_cases r : TopSeek.root s = true
    · rw [if_pos r]
    · have f : TopSeek.full s = false := by
        cases hf : TopSeek.full s
        · rfl
        · exact absurd ⟨Bool.eq_false_iff.mpr r, hf⟩ miss
      rw [if_neg r, if_neg (by simp [f]), if_neg (by simp [notTip])]
  have spanA : TopSeek.Span (a.getReg .x4) 64 := by rw [x4a, x4]; exact span
  obtain ⟨t, r2, p2, ch⟩ := LogHeap.Seek.Window.join ⟨.ht2, seek_W⟩ at6 spanA
  have ea : a.mem = s.mem := ka.mem
  have x4a' : a.getReg .x4 = addr q := x4a.trans x4
  have notLive : TopSeek.live a = false := by
    rw [TopSeek.live, field, x4a']
    have c : word a (addr q) 28 = cursor s q := by rw [word_congr ea]; rfl
    rw [c, fresh]
    rfl
  have notBatch : TopSeek.batch a = false := by
    rw [TopSeek.batch, regsA.mode]
    rfl
  have jpc : TopSeek.joinPC a = 0 := by
    rw [TopSeek.joinPC, if_neg (by simp [notLive]), if_neg (by simp [notBatch])]
  have jcost : TopSeek.joinCost a = 12 := by
    rw [TopSeek.joinCost, if_neg (by simp [notLive]), if_neg (by simp [notBatch])]
  rw [jcost] at r2
  rw [jpc] at p2
  have fxa : Fixed .ht2 q a := by
    have := (seek.inv.congr ea regsA).fixed q ⟨inner.1, by omega⟩
    exact this
  have frame : t.getReg .x4 = addr (2*q + demand s q % 2) := by
    rw [ch.frame, if_neg (by simp [notLive, notBatch]), draw_field fxa inner x4a',
      demand_congr ea]
  have et : t.mem = s.mem := ch.mem.trans ea
  have regsT := regsA.kept ch.toKept
  have half : (2*q + demand s q % 2) / 2 = q := by omega
  have two : 2 ≤ 2*q + demand s q % 2 := by unfold Inner at inner; omega
  refine ⟨t, _, run_kept (r1.trans r2) (ka.trans ch.toKept), Or.inr ⟨?_, ⟨?_, frame,
    (seek.inv.congr et regsT).repoint, ?_, ⟨by omega, by omega⟩⟩, ordinary_congr et,
    blocks_congr et⟩⟩
  · unfold TopSeek.seekCost
    split <;> (try split) <;> omega
  · exact p2.trans (by decide)
  · refine .down _ two ?_ ?_ ?_
    · rw [half, cursor_congr et]
      exact fresh
    · rw [half, demand_congr et]
      omega
    · rw [half]
      exact seek.path.congr et

#print axioms run_hash
#print axioms descend

end Alias29.U2752.LogCap.View
