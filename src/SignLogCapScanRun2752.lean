import SignLogCapLeafRun2752
import SignLogCapPairInv2752
import SignLogHeadSeek2752
import SignLogHeadCalls2752
import SignLogCapSeek2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Induction" and "Cut
costs". The machine halves of the descent and the scan of the HT2
engine, from a seek or a return into an internal frame, built on the
shared seek window lemmas (LogHeap.Seek) and the capped Scan helper. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity)
open TopSeek (word)
open Tree (used demand cursor slot range ordinary blocks done)
open Geom (listNat)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {l : Layer} {s t : MachineState} {q : Nat} {im : Image}

/-! ### Memory-only views -/

theorem demand_mem (hm : t.mem = s.mem) (j : Nat) : demand t j = demand s j := by
  unfold demand word; rw [mem_get hm]

theorem cursor_mem (hm : t.mem = s.mem) (j : Nat) : cursor t j = cursor s j := by
  unfold cursor word; rw [mem_get hm]

theorem path_mem (hm : t.mem = s.mem) : ∀ {n}, Path s n → Path t n
  | _, .root => .root
  | _, .down n h2 c d p => .down n h2 (by rw [cursor_mem hm]; exact c)
      (by rw [demand_mem hm]; exact d) (path_mem hm p)

/-- The frame invariant depends on the registers only through `Regs`. -/
theorem inv_mem {p p' : Nat} (hm : t.mem = s.mem) (rg : Regs t) (inv : Inv l p false s) :
    Inv l p' false t := by
  refine ⟨rg, fun j fj => fixed_mem hm (inv.fixed j fj), fun j fj => filled_mem hm (inv.filled j fj),
    ?_, ?_, ?_, inv.root.mem (inv.filled 2 (frame_two l).1).room (inv.filled 3 (frame_two l).2).room hm⟩
  · intro j ij
    have c := inv.counts j ij
    simp only [Counts, Bool.false_and] at c ⊢
    rw [used_mem hm, used_mem hm, demand_mem hm, cursor_mem hm]
    exact c
  · intro j j2 ij
    have sv := inv.saved j j2 ij
    unfold Saved at sv ⊢
    rw [cursor_mem hm, demand_mem hm]
    exact sv
  · intro j j2 ij x r
    obtain ⟨i, ii, xe⟩ := r
    rw [used_mem hm] at ii
    obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, ii, xe⟩
    have w16 : word t x 16 = word s x 16 := by unfold word; rw [mem_get hm]
    have w20 : word t x 20 = word s x 20 := by unfold word; rw [mem_get hm]
    rw [w16, w20]
    obtain ⟨a, ha, ea⟩ := r16
    obtain ⟨b, hb, eb⟩ := r20
    exact ⟨⟨a, by rw [used_mem hm]; exact ha, ea⟩, ⟨b, by rw [used_mem hm]; exact hb, eb⟩⟩

/-! ### The descent -/

theorem left_val (hq : q < 992) : ((w q <<< (7 : Nat)) + 0x92000 : Word) = addr (2*q) := by
  apply BitVec.eq_of_toNat_eq
  rw [addr_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (0x92000 : Word).toNat = 0x92000 from rfl, Nat.shiftLeft_eq]
  unfold base
  omega

theorem draw_val (hq : q < 992) (x : Word) :
    addr (2*q) + ((x &&& 1) <<< (6 : Nat)) = addr (2*q + x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [addr_nat (j := 2*q + x.toNat % 2) (by omega), BitVec.toNat_add, addr_nat (j := 2*q) (by omega),
    BitVec.toNat_shiftLeft, BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
  unfold base
  omega

/-- A seek at an internal frame without a saved cursor and with room
(or at the root) descends to the child its demand selects, writing
nothing. -/
theorem descend_cut (c : CodeAt im 0x4f2c CapEngine.front) (sk : Seek .ht2 q s)
    (inner : Inner .ht2 q) (fresh : cursor s q = 0)
    (open_ : q = 1 ∨ used .ht2 s q < capacity .ht2 q) :
    ∃ t n, Steps im s n n t ∧ n ≤ 18 ∧ Seek .ht2 (2*q + demand s q % 2) t ∧
      ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s := by
  have cq : q < 512 := inner.2
  have hq : q < 1984 := by omega
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have fx := sk.inv.fixed q sk.inside
  have fl := sk.inv.filled q sk.inside
  have hl := Geom.listNat_high .ht2 hq
  have ln := Geom.lists_nat .ht2 q (by omega)
  have notTip : TopSeek.tip s = false := by
    unfold TopSeek.tip TopSeek.field
    rw [sk.frame, word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_pos (show q < count .ht2 / 2 from cq), left_val (by omega),
      CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [addr_nat (by omega)] at this
    unfold base at this
    simp at this
  obtain ⟨u, ru, pu, x4u, ku⟩ := LogHeap.Seek.seek (.inr ⟨by decide, cap_window c, cap_room c⟩)
    (by rw [sk.pc]; rfl) (by rw [sk.frame]; exact ⟨aligned hq rfl, by unfold MEMORY_BYTES; omega⟩)
  have spc : LowerSeek.seekPC 0x4f2c s = 6 ∧ TopSeek.seekCost s ≤ 6 := by
    by_cases r : TopSeek.root s = true
    · simp [LowerSeek.seekPC, TopSeek.seekCost, r]
    · have nr : TopSeek.root s = false := by simpa using r
      have notFull : TopSeek.full s = false := by
        rcases open_ with e | room
        · exfalso; apply r; unfold TopSeek.root; rw [sk.frame, sk.inv.regs.root, e]; simp
        · unfold TopSeek.full TopSeek.field
          have nk := Geom.slot_nat .ht2 hq fl.room
          rw [sk.frame, end_word hq fl, word_at hq, show (BitVec.ofNat 64 8 : Word) = 8 from rfl,
            fx.limit, CapEngine.zext_trunc (by rw [Geom.limit_nat .ht2 hq]; omega)]
          unfold BitVec.ult
          rw [nk, Geom.limit_nat .ht2 hq]
          simp
          omega
      simp [LowerSeek.seekPC, TopSeek.seekCost, nr, notFull, notTip]
  rw [spc.1] at pu
  have hm := ku.mem
  have rgu : Regs u := regs_keep sk.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ku.regs _ (by decide))
  have x4' : u.getReg .x4 = addr q := by rw [x4u]; exact sk.frame
  obtain ⟨t, rt, pt, ch⟩ := LogHeap.Seek.Window.join (cap_window c) pu
    (by rw [x4']; exact ⟨aligned hq rfl, by unfold MEMORY_BYTES; omega⟩)
  have fld : ∀ o, TopSeek.field u o = word s (addr q) o := fun o => by
    unfold TopSeek.field; rw [x4']; unfold word; rw [mem_get hm]
  have notLive : TopSeek.live u = false := by
    unfold TopSeek.live; rw [fld]; change (cursor s q != 0) = false; rw [fresh]; rfl
  have notBatch : TopSeek.batch u = false := by
    unfold TopSeek.batch; rw [rgu.mode]; rfl
  rw [show TopSeek.joinPC u = 0 by simp [TopSeek.joinPC, notLive, notBatch],
    show TopSeek.joinCost u = 12 by simp [TopSeek.joinCost, notLive, notBatch]] at *
  have hmt : t.mem = s.mem := ch.mem.trans hm
  have rgt : Regs t := regs_keep sk.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (ch.regs _ (by decide)).trans (ku.regs _ (by decide)))
  have x4t : t.getReg .x4 = addr (2*q + demand s q % 2) := by
    rw [ch.frame, if_neg (by simp [notLive, notBatch]), TopSeek.draw, TopSeek.offset, TopSeek.side,
      fld, fld, word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_pos (show q < count .ht2 / 2 from cq), left_val (by omega),
      CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]
    exact draw_val (by omega) _
  have q1 := inner.1
  have cnt : count .ht2 = 1024 := rfl
  have cc : 2*q + demand s q % 2 < count .ht2 := by rw [cnt]; omega
  refine ⟨t, _, ru.trans rt, by omega, ⟨by rw [pt]; rfl, x4t, inv_mem hmt rgt sk.inv, ?_,
    ⟨by omega, cc⟩⟩, ordinary_mem hmt, blocks_mem hmt⟩
  refine .down _ (by omega) ?_ ?_ ?_
  · rw [show (2*q + demand s q % 2)/2 = q by omega, cursor_mem hmt]; exact fresh
  · rw [show (2*q + demand s q % 2)/2 = q by omega, demand_mem hmt]; omega
  · rw [show (2*q + demand s q % 2)/2 = q by omega]; exact path_mem hmt sk.path

/-! ### Into the partner test -/

theorem sib_xor : ∀ q : Fin 512, ∀ e : Fin 2,
    addr (2*q.val + e.val) ^^^ 64 = addr (2*q.val + (1 - e.val)) := by decide +kernel

theorem word_lt (u : MachineState) (p : Word) (o : Nat) : (word u p o).toNat < 2^32 := by
  unfold word
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

theorem disp_val {x : Word} (hx : x.toNat < 2^32) :
    (x >>> (1 : Nat)) <<< (5 : Nat) = w (32 * (x.toNat / 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem side_val (x : Word) : x &&& 1 = w (x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat]
  omega

theorem side_shift (x : Word) : (x &&& 1) <<< (5 : Nat) = w (32 * (x.toNat % 2)) := by
  rw [side_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem span_addr {j : Nat} (hj : j < 1984) : TopSeek.Span (addr j) 64 := by
  have := addr_nat (Nat.le_of_lt hj); unfold base at this
  exact ⟨by rw [this]; omega, by unfold MEMORY_BYTES; rw [this]; omega⟩

theorem word_mem {u : MachineState} (hm : u.mem = s.mem) (p : Word) (o : Nat) :
    word u p o = word s p o := by
  unfold word; rw [mem_get hm]

theorem scan_regs (t : MachineState) (a : Word) (r : Reg) (h1 : r ≠ .x1) (h21 : r ≠ .x21) :
    ((LogHeads.Scan.tagged (LogHeads.scanning .ht2 t)).setPC a).getReg r = t.getReg r := by
  cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h21

/-- At a return the child has its new record σ/2 and the sibling exactly
the partner range. -/
theorem ret_used (rt : Ret .ht2 q s) :
    used .ht2 s (2*q + demand s q % 2) = demand s q / 2 + 1 ∧
      used .ht2 s (2*q + (1 - demand s q % 2)) = range (demand s q) := by
  obtain ⟨e0, e1⟩ := counts_of (p := true) (j := q) rfl
    (by have := rt.inv.counts q rt.inner; simpa using this)
  unfold range
  rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m
  · have h0 : 2*q + demand s q % 2 = 2*q := by omega
    have h1 : 2*q + (1 - demand s q % 2) = 2*q+1 := by omega
    rw [h0, h1, e0, e1]
    simp [m] <;> omega
  · have h0 : 2*q + demand s q % 2 = 2*q+1 := by omega
    have h1 : 2*q + (1 - demand s q % 2) = 2*q := by omega
    rw [h0, h1, e0, e1]
    simp [m] <;> omega

/-- A return into an internal nonroot frame q reaches the partner test
(word 39) in 19 steps, writing nothing: x16 at the sibling's first
record, x22 past its record `range σ`, x20 at the returning child's
record σ/2, and x21 its label. -/
theorem ret_entry (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (rt : Ret .ht2 q s)
    (q2 : 2 ≤ q) :
    ∃ v, Steps SignerLog.image s (6+9+1+3) (6+9+1+3) v ∧ v.pc = TopSeek.loc 0x4f2c 39 ∧
      v.mem = s.mem ∧ Regs v ∧
      v.getReg .x4 = addr q ∧ v.getReg .x13 = word s (addr q) 24 ∧
      v.getReg .x14 = w (demand s q % 2) ∧
      v.getReg .x16 = slot .ht2 (2*q + (1 - demand s q % 2)) 0 ∧
      v.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2) ∧
      v.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q)) := by
  have cq : q < 512 := rt.inner.2
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : 2*q + demand s q % 2 < 1984 := by omega
  have hb : 2*q + (1 - demand s q % 2) < 1984 := by omega
  have hq : q < 1984 := by omega
  have frc : Frame .ht2 (2*q + demand s q % 2) := ⟨by omega, show _ < 1024 by omega⟩
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have fxc := rt.inv.fixed _ frc
  have fxb := rt.inv.fixed _ frb
  have par : word s (addr (2*q + demand s q % 2)) 20 = addr q := by
    rw [parent_word hc fxc]; congr 1; omega
  have sib : addr (2*q + demand s q % 2) ^^^ 64 = addr (2*q + (1 - demand s q % 2)) :=
    sib_xor ⟨q, cq⟩ ⟨demand s q % 2, m2⟩
  have fs20 : TopSeek.field s 20 = addr q := by unfold TopSeek.field; rw [rt.child, par]
  obtain ⟨u, ru, pu, ku, x4u, x9u, x8u, x13u, x14u, x16u⟩ :=
    LogHeap.Seek.Window.resume (cap_window c) (s := s) (by rw [rt.pc]; rfl)
      (by rw [rt.child]; exact span_addr hc) (by rw [fs20]; exact span_addr hq)
      (by rw [rt.child, sib]; exact span_addr hb)
  rw [fs20] at x4u x13u x14u
  rw [rt.child] at x9u x8u x16u
  rw [sib] at x8u x16u
  have hmu := ku.mem
  have ru' : ∀ r, r ∉ TopSeek.scratch → u.getReg r = s.getReg r := fun r h => ku.regs r h
  have bu : TopSeek.batch u = false := by
    unfold TopSeek.batch; rw [ru' _ (by decide), rt.inv.regs.mode]; rfl
  obtain ⟨t, rtt, ptt, rg⟩ := LogHeap.Seek.Window.range (cap_window c) pu
    (by rw [x8u]; exact span_addr hb) (by rw [x9u]; exact span_addr hc)
  rw [show TopSeek.rowCost u = 9 by simp [TopSeek.rowCost, bu]] at rtt
  rw [show TopSeek.rowPC u = 38 by simp [TopSeek.rowPC, bu]] at ptt
  have hmt : t.mem = s.mem := rg.mem.trans hmu
  have rt' : ∀ r, r ∉ TopSeek.scratch → t.getReg r = s.getReg r := fun r h =>
    (rg.regs r h).trans (ru' r h)
  have ln := Geom.lists_nat .ht2 _ hc
  have lnb := Geom.lists_nat .ht2 _ hb
  have hlc := Geom.listNat_high .ht2 hc
  have hlb := Geom.listNat_high .ht2 hb
  have dl := word_lt s (addr q) 24
  have dq : (word s (addr q) 24).toNat = demand s q := rfl
  have x20t : t.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2) := by
    rw [rg.drawPtr]
    unfold TopSeek.current TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x9u, x13u, word_mem hmu, start_word hc fxc, disp_val dl, dq]
    rfl
  have x22t : t.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q)) := by
    rw [rg.stop]
    simp only [TopSeek.clipped, bu, Bool.false_and, Bool.false_eq_true, if_false]
    unfold TopSeek.limit TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x8u, x13u, x14u, word_mem hmu, start_word hb fxb, disp_val dl, dq,
      TopSeek.side, side_shift, dq]
    unfold slot range
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have pc38 : t.pc = LogHeads.scanPC .ht2 := by rw [ptt]; rfl
  have call := LogHeads.scan_call pc38
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have uc := ret_used rt
  have roomc := (rt.inv.filled _ frc).room
  have nc := Geom.slot_nat .ht2 hc (i := demand s q / 2) (by omega)
  have lmc := listNat_mod .ht2 (2*q + demand s q % 2)
  have deep := LogHeads.Scan.deeper LogHeads.Scan.scanSite (s := LogHeads.scanning .ht2 t) rfl
    (by
      rw [show (LogHeads.scanning .ht2 t).getReg .x20 = t.getReg .x20 from rfl, x20t]
      refine TopSeek.Span.load (size := 32) ⟨?_, ?_⟩ 24 (by decide) (by decide)
      · unfold slot; rw [nc]; omega
      · unfold slot MEMORY_BYTES; rw [nc]; omega)
    (by
      show t.getReg .x4 ≠ t.getReg .x6
      rw [rg.frame, x4u, rt' _ (by decide), rt.inv.regs.root]
      intro e
      have := congrArg BitVec.toNat e
      rw [aq, addr_nat (by decide)] at this; unfold base at this; omega)
  have rgt : Regs t := regs_keep rt.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact rt' _ (by decide))
  refine ⟨_, ((ru.trans rtt).trans call).trans deep, ?_, hmt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((LogHeads.scanning .ht2 t).getReg .x1 &&& ~~~1#64) = TopSeek.loc 0x4f2c 39
    rw [show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
    decide
  · exact regs_keep rgt (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact scan_regs _ _ _ (by decide) (by decide))
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.frame, x4u]
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.step, x13u]
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.side, x14u, TopSeek.side, side_val]; rfl
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.cursor, x16u, TopSeek.first_eq, start_word hb fxb]
    simp [slot]
  · rw [scan_regs _ _ _ (by decide) (by decide), x20t]
  · rw [scan_regs _ _ _ (by decide) (by decide), x22t]

#print axioms ret_entry

/-! ### Out of the partner test -/

theorem step_word {p : Word} {m : Word} (e : t.getMem (p + 24) = m) :
    word t p 24 = (extractWord32 m 0).zeroExtend 64 ∧ word t p 28 = (extractWord32 m 1).zeroExtend 64 := by
  unfold word
  rw [show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
    show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,
    show byteOffset (BitVec.ofNat 64 24) / 4 = 0 from rfl,
    show byteOffset (BitVec.ofNat 64 28) / 4 = 1 from rfl, e]
  exact ⟨rfl, rfl⟩

/-- The partner range ran out: the advance wrote σ+1 and a clear cursor
into frame q and jumped to the seek. -/
theorem loop_exhaust {v : MachineState} {pend : Bool} (inv : Inv .ht2 q pend s)
    (ex : (pend || cursor s q != 0) = true) (path : Path s q) (inner : Inner .ht2 q) (q2 : 2 ≤ q)
    (hd : done .ht2 s q ≤ range (demand s q))
    (hv : v.mem = s.mem) (x4 : v.getReg .x4 = addr q) (x13 : v.getReg .x13 = word s (addr q) 24)
    (rg : Regs v) (pc : t.pc = 0x4f2c) (wr : TopSeek.Write v t (TopSeek.incWord v)) :
    Seek .ht2 q t ∧
      ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s + 4 * done .ht2 s q ∧
      blocks .ht2 t = blocks .ht2 s := by
  have cq : q < 512 := inner.2
  have sa : TopSeek.stateAddr v = addr q + 24 := by unfold TopSeek.stateAddr; rw [x4]
  have keepE : ∀ a, a ≠ addr q + 24 → t.getMem a = s.getMem a := fun a h => by
    rw [wr.keep a (by rw [sa]; exact h), mem_get hv]
  have st := wr.stored
  rw [sa] at st
  obtain ⟨w24, w28⟩ := step_word st
  unfold TopSeek.incWord at w24 w28
  rw [(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).1, x13] at w24
  rw [(WordMem.extractWord32_replaceWord32_same _ _).2] at w28
  have cnt := inv.counts q inner
  have f0 := (inv.filled (2*q) ⟨by omega, show _ < 1024 by omega⟩).room
  have f1 := (inv.filled (2*q+1) ⟨by omega, show _ < 1024 by omega⟩).room
  have dr := demand_room (show q < 992 by omega) ex (by simpa using cnt) f0 f1
  have hi := Geom.listNat_high .ht2 (show 2*q < 1984 by omega)
  have dq : (word s (addr q) 24).toNat = demand s q := rfl
  have hdem : demand t q = demand s q + 1 := by
    unfold demand
    rw [w24, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, dq,
      show (1 : Word).toNat = 1 from rfl]
    omega
  have hcur : cursor t q = 0 := by unfold cursor; rw [w28]; rfl
  have rgt : Regs t := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact wr.regs _ (by decide))
  exact seek_of_exhaust keepE inv ex path inner q2 hdem hcur hd (by rw [pc]; rfl)
    (by rw [wr.frame, x4]) rgt

#print axioms loop_exhaust

/-! ### The pair record -/

theorem off_ne24 (hq : q < 1984) {o : Nat} (ho : o < 64) (h : o ≠ 24) :
    addr q + w o ≠ addr q + 24 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, addr_nat (Nat.le_of_lt hq), BitVec.toNat_ofNat,
    show (24 : Word).toNat = 24 from rfl] at this
  unfold base at this
  omega

theorem word_keep24 {u : MachineState} (hq : q < 1984)
    (keepU : ∀ a, a ≠ addr q + 24 → u.getMem a = s.getMem a) (o : Nat)
    (ho : (alignToDword (BitVec.ofNat 64 o)).toNat < 64)
    (h : (alignToDword (BitVec.ofNat 64 o)).toNat ≠ 24) :
    word u (addr q) o = word s (addr q) o := by
  unfold word
  rw [keepU]
  have := off_ne24 hq ho h
  simpa [BitVec.ofNat_toNat] using this

theorem span_slot {j i : Nat} (hj : j < 1984) (hi : i < capacity .ht2 j) {n : Nat} (hn : n ≤ 32) :
    TopSeek.Span (slot .ht2 j i) n := by
  have ni := Geom.slot_nat .ht2 hj (Nat.le_of_lt hi)
  have h := Geom.listNat_high .ht2 hj
  have m := listNat_mod .ht2 j
  unfold slot
  exact ⟨by rw [ni]; omega, by unfold MEMORY_BYTES; rw [ni]; omega⟩

/-- The pair record cut of the HT2 engine between its hash call: from the
matched pair at word 115 of an internal frame q ≥ 4 with room, through
the pair hash to the return into q's parent. Only the cursor dword of q
may differ between u and s. -/
theorem pair_chain (c : CodeAt im 0x4f2c CapEngine.front) (hc : CodeAt im 0x3c54 CapEngine.helperCode)
    (H : MachineState → BitVec 256) {u : MachineState}
    (pc : u.pc = TopSeek.loc 0x4f2c 115) (x4 : u.getReg .x4 = addr q) (rg : Regs u)
    (inner : Inner .ht2 q) (q4 : 4 ≤ q) (fx : Fixed .ht2 q s) (fl : Filled .ht2 q s)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q)
    (keepU : ∀ a, a ≠ addr q + 24 → u.getMem a = s.getMem a)
    {a b : Nat} (ha : a < capacity .ht2 (2*q)) (hb : b < capacity .ht2 (2*q+1))
    (x17 : u.getReg .x17 = slot .ht2 (2*q) a) (x18 : u.getReg .x18 = slot .ht2 (2*q+1) b) :
    ∃ s1 t n,
      Steps im u (1+12) (1+12) s1 ∧ s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
      Steps im (writeHash s1 (H s1)) (1 + (27+n)) (1 + (45+n)) t ∧ n ≤ 7 * used .ht2 s q + 10 ∧
      t.pc = LowerFrames.seekPC .ht2 + 72 ∧ t.getReg .x4 = addr q ∧ Regs t ∧
      (∀ x, ¬ Touched .ht2 q x → x ≠ addr q + 24 → t.getMem x = s.getMem x) ∧
      t.getMem (addr q + 24) = u.getMem (addr q + 24) ∧
      t.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1
        ((lists .ht2 q + w (32*(used .ht2 s q + 1))).truncate 32) ∧
      word t (slot .ht2 q (used .ht2 s q)) 16 = slot .ht2 (2*q) a ∧
      word t (slot .ht2 q (used .ht2 s q)) 20 = slot .ht2 (2*q+1) b ∧
      (∀ i, i < used .ht2 s q → word t (slot .ht2 q i) 16 = word s (slot .ht2 q i) 16 ∧
        word t (slot .ht2 q i) 20 = word s (slot .ht2 q i) 20) := by
  have cq : q < 512 := inner.2
  have hq : q < 1984 := by omega
  have hl := Geom.listNat_high .ht2 hq
  have low := Geom.listNat_low .ht2 q
  have ln := Geom.lists_nat .ht2 q (by omega)
  have aq := addr_nat (Nat.le_of_lt hq)
  have ap := addr_nat (show q/2 ≤ 1984 by omega)
  unfold base at aq ap
  have s0 := span_slot (show 2*q < 1984 by omega) ha (n := 16) (by decide)
  have s1' := span_slot (show 2*q+1 < 1984 by omega) hb (n := 16) (by decide)
  have n0 := Geom.slot_nat .ht2 (show 2*q < 1984 by omega) (Nat.le_of_lt ha)
  have n1 := Geom.slot_nat .ht2 (show 2*q+1 < 1984 by omega) (Nat.le_of_lt hb)
  have l0 := Geom.listNat_low .ht2 (2*q)
  have l1 := Geom.listNat_low .ht2 (2*q+1)
  have h0 := Geom.listNat_high .ht2 (show 2*q < 1984 by omega)
  have h1 := Geom.listNat_high .ht2 (show 2*q+1 < 1984 by omega)
  obtain ⟨u1, r0, p0, same⟩ := CapEngine.root_pair c pc
  have notRoot : (u.getReg .x4 == u.getReg .x6) = false := by
    rw [x4, rg.root]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [aq, addr_nat (by decide)] at this; unfold base at this; omega
  rw [notRoot] at p0
  simp only [Bool.false_eq_true, if_false] at p0
  have g0 : ∀ r, u1.getReg r = u.getReg r := same.1
  obtain ⟨s1, r1, p1, k1, m1⟩ := CapEngine.pair_load c p0 (by rw [g0]; exact rg.buffer)
    (by rw [g0, x4]; exact span_addr hq)
    (by rw [g0, x17]; exact s0) (by rw [g0, x18]; exact s1')
    (by rw [g0, x17]; unfold slot; rw [n0]; omega) (by rw [g0, x18]; unfold slot; rw [n1]; omega)
  have g1 : ∀ r, r ≠ .x8 → (writeHash s1 (H s1)).getReg r = u.getReg r := fun r h => by
    rw [wh_reg, k1 r h, g0]
  obtain ⟨s3, r3, p3, k3, m3⟩ := CapEngine.pair_limbs (s := writeHash s1 (H s1)) c
    (by show s1.pc + 4 = _; rw [p1]; decide)
  have g3 : ∀ r, r ≠ .x8 → r ≠ .x19 → s3.getReg r = u.getReg r := fun r h8 h19 => by
    rw [k3 r h19, g1 r h8]
  have M1 : ∀ x, CapEngine.Outside x → (writeHash s1 (H s1)).getMem x = u.getMem x := by
    intro x hx
    rw [CapEngine.hash_frame (by rw [k1 _ (by decide), g0]; exact rg.input) _ x hx, m1 x hx, same.2]
  have M3 : ∀ x, CapEngine.Outside x → s3.getMem x = u.getMem x := fun x hx => by
    rw [m3 x, M1 x hx]
  have x43 : s3.getReg .x4 = addr q := by rw [g3 _ (by decide) (by decide)]; exact x4
  have nk := Geom.slot_nat .ht2 hq (Nat.le_of_lt (Nat.lt_of_succ_le room))
  have W : ∀ o, (alignToDword (BitVec.ofNat 64 o)).toNat < 64 →
      (alignToDword (BitVec.ofNat 64 o)).toNat ≠ 24 → word s3 (addr q) o = word s (addr q) o :=
    fun o h1 h2 => (word_outside M3 hq o h1).trans (word_keep24 hq keepU o h1 h2)
  have eOf : CapEngine.endOf s3 = lists .ht2 q + w (32 * used .ht2 s q) := by
    rw [CapEngine.endOf_word, x43, W 4 (by decide) (by decide), end_word hq fl]
  have sOf : CapEngine.startOf s3 = lists .ht2 q := by
    rw [CapEngine.startOf_word, x43, W 0 (by decide) (by decide), start_word hq fx]
  have pOf : CapEngine.parentOf s3 = addr (q/2) := by
    rw [CapEngine.parentOf_word, x43, W 20 (by decide) (by decide), parent_word hq fx]
  have x6 : s3.getReg .x6 = addr 1 := by rw [g3 _ (by decide) (by decide)]; exact rg.root
  have x7 : s3.getReg .x7 = 0 := by rw [g3 _ (by decide) (by decide)]; exact rg.mode
  have x12 : s3.getReg .x12 = 0x2040 := by rw [g3 _ (by decide) (by decide)]; exact rg.input
  obtain ⟨t, n, rt, nb, pt, _, kt, endm, linkm, other⟩ := CapEngine.record_run c hc p3
    (by rw [x43]; exact span_addr hq)
    (by rw [x12]; exact ⟨by decide, by unfold MEMORY_BYTES; decide⟩)
    (by rw [pOf]; refine ⟨by omega, ?_⟩; unfold MEMORY_BYTES; omega)
    (by rw [pOf, eOf, nk, ap]; omega)
    (by
      rw [pOf, x6]; intro e
      have := congrArg BitVec.toNat e
      rw [ap, addr_nat (by decide)] at this; unfold base at this; omega)
    x7 (used .ht2 s q) (by rw [eOf, sOf]) (by omega)
    (by
      intro i hi
      rw [sOf]
      have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
      refine ⟨by rw [ni]; have := listNat_mod .ht2 q; omega, ?_⟩
      unfold MEMORY_BYTES; rw [ni]; omega)
    (by rw [x43, sOf, ln, aq]; omega)
  have GT : ∀ r, r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 →
      r ≠ .x19 → r ≠ .x26 → t.getReg r = u.getReg r :=
    fun r a b c d e f g h i => by rw [kt r a b c d e f g h i, g3 r b h]
  have RS1 : Regs s1 := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (k1 _ (by decide)).trans (g0 _))
  have RSt : Regs t := regs_keep rg (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact GT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
  have k1' := Nat.lt_of_succ_le room
  have x17' : s3.getReg .x17 = slot .ht2 (2*q) a := by rw [g3 _ (by decide) (by decide)]; exact x17
  have x18' : s3.getReg .x18 = slot .ht2 (2*q+1) b := by rw [g3 _ (by decide) (by decide)]; exact x18
  have ao : CapEngine.Outside (addr q) := Or.inr (by rw [aq]; omega)
  have a24 : addr q ≠ addr q + 24 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl] at this; omega
  -- the frame side of `other`, for an address below the lists
  have below : ∀ x : Word, x.toNat < 0xc0000 → x ≠ addr q → CapEngine.Outside x →
      t.getMem x = u.getMem x := by
    intro x hx nq ho
    rw [other x ?_ ?_ ?_ ?_ ?_ ?_, M3 x ho]
    · rw [x43]; exact nq
    · intro e; rw [e, eOf, nk] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] at hx; omega
    · intro e; rw [e, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] at hx; omega
    · intro i hi e
      have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
      rw [e, BitVec.toNat_add, sOf, show (lists .ht2 q + BitVec.ofNat 64 (32*i)).toNat = _ from ni,
        show (24 : Word).toNat = 24 from rfl] at hx
      omega
  have sum : lists .ht2 q + w (32 * used .ht2 s q) + 32 = lists .ht2 q + w (32*(used .ht2 s q + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ln, show (32 : Word).toNat = 32 from rfl]
    omega
  have e16 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 16) = CapEngine.endOf s3 + 16 := by
    rw [eOf]; rfl
  have e20 : slot .ht2 q (used .ht2 s q) + alignToDword (BitVec.ofNat 64 20) = CapEngine.endOf s3 + 16 := by
    rw [eOf]; rfl
  refine ⟨s1, t, n, r0.trans r1, p1, RS1, r3.trans rt, nb, by rw [pt]; decide,
    by rw [GT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact x4, RSt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ua h24
    have ho : CapEngine.Outside x := by
      by_contra no
      exact ua (Or.inr (Or.inl no))
    rw [other x ?_ ?_ ?_ ?_ ?_ ?_, M3 x ho, keepU x h24]
    · rw [x43]; intro e; exact ua (Or.inl e)
    · intro e; apply ua; apply in_list <;> rw [e, eOf, nk] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] <;> omega
    · intro e; apply ua
      apply in_list <;> rw [e, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] <;> omega
    · intro i hi e; apply ua
      have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
      apply in_list <;> rw [e, BitVec.toNat_add, sOf, show (lists .ht2 q + BitVec.ofNat 64 (32*i)).toNat = _ from ni,
        show (24 : Word).toNat = 24 from rfl] <;> omega
  · apply below
    · rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl]; omega
    · exact fun e => a24 e.symm
    · right; rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl]; omega
  · rw [x43, M3 _ ao, eOf, sum, keepU _ a24] at endm
    exact endm
  · unfold word
    rw [e16, linkm, show byteOffset (BitVec.ofNat 64 16) / 4 = 0 from rfl,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1, x17']
    exact CapEngine.zext_trunc (by unfold slot; rw [n0]; omega)
  · unfold word
    rw [e20, linkm, show byteOffset (BitVec.ofNat 64 20) / 4 = 1 from rfl,
      (WordMem.extractWord32_replaceWord32_same _ _).2, x18']
    exact CapEngine.zext_trunc (by unfold slot; rw [n1]; omega)
  · intro i hi
    have ni := Geom.slot_nat .ht2 hq (show i ≤ capacity .ht2 q by omega)
    have nn : (slot .ht2 q i + 16).toNat = listNat .ht2 q + 32*i + 16 := by
      unfold slot; rw [BitVec.toNat_add, ni, show (16 : Word).toNat = 16 from rfl]; omega
    have tm : t.getMem (slot .ht2 q i + 16) = s.getMem (slot .ht2 q i + 16) := by
      rw [other _ ?_ ?_ ?_ ?_ ?_ ?_, M3 _ (Or.inr (by rw [nn]; omega)), keepU]
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl] at this; omega
      · rw [x43]; intro e; have := congrArg BitVec.toNat e; rw [nn, aq] at this; omega
      · intro e; have := congrArg BitVec.toNat e; rw [nn, eOf, nk] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (8 : Word).toNat = 8 from rfl] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (16 : Word).toNat = 16 from rfl] at this; omega
      · intro e; have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, eOf, nk, show (24 : Word).toNat = 24 from rfl] at this; omega
      · intro i' hi' e
        have ni' := Geom.slot_nat .ht2 hq (show i' ≤ capacity .ht2 q by omega)
        have := congrArg BitVec.toNat e
        rw [nn, BitVec.toNat_add, sOf, show (lists .ht2 q + BitVec.ofNat 64 (32*i')).toNat = _ from ni',
          show (24 : Word).toNat = 24 from rfl] at this
        omega
    unfold word
    rw [show alignToDword (BitVec.ofNat 64 16) = 16 from rfl,
      show alignToDword (BitVec.ofNat 64 20) = 16 from rfl, tm]
    exact ⟨rfl, rfl⟩

#print axioms pair_chain

/-! ### The return cut -/

theorem slot_shift (j i : Nat) : slot .ht2 j 0 + w (32*i) = slot .ht2 j i := by
  unfold slot
  rw [Nat.mul_zero, show (w 0 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem slot_next {j i : Nat} (hj : j < 1984) (hi : i + 1 ≤ capacity .ht2 j) :
    slot .ht2 j i + 32 = slot .ht2 j (i+1) := by
  have a := Geom.slot_nat .ht2 hj (i := i) (by omega)
  have b := Geom.slot_nat .ht2 hj hi
  apply BitVec.eq_of_toNat_eq
  unfold slot at *
  rw [BitVec.toNat_add, a, b, show (32 : Word).toNat = 32 from rfl]
  have := Geom.listNat_high .ht2 hj
  omega

theorem cap_words (c : CodeAt im 0x4f2c CapEngine.front) :
    CodeAt im 0x4f2c (LogHeap.Seek.words .ht2) := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub c 0 65 (by decide +kernel)
  rw [show (CapEngine.front.drop 0).take 65 = LogHeap.Seek.words .ht2 by decide +kernel,
    show (0x4f2c : Word) + BitVec.ofNat 64 (4 * 0) = 0x4f2c from rfl] at h
  exact h

theorem slot_add {j d i : Nat} (hj : j < 1984) (h : d + i ≤ capacity .ht2 j) :
    slot .ht2 j d + w (32*i) = slot .ht2 j (d+i) := by
  have a := Geom.slot_nat .ht2 hj (i := d) (by omega)
  have b := Geom.slot_nat .ht2 hj h
  apply BitVec.eq_of_toNat_eq
  unfold slot at *
  rw [BitVec.toNat_add, a, b, BitVec.toNat_ofNat]
  have := Geom.listNat_high .ht2 hj
  omega

/-- The counts of q's children when q holds its extra record. -/
theorem pair_used {pend : Bool} (inv : Inv .ht2 q pend s) (ex : (pend || cursor s q != 0) = true)
    (inner : Inner .ht2 q) :
    used .ht2 s (2*q + demand s q % 2) = demand s q / 2 + 1 ∧
      used .ht2 s (2*q + (1 - demand s q % 2)) = range (demand s q) := by
  obtain ⟨e0, e1⟩ := counts_of ex (by have := inv.counts q inner; simpa using this)
  unfold range
  rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m
  · have h0 : 2*q + demand s q % 2 = 2*q := by omega
    have h1 : 2*q + (1 - demand s q % 2) = 2*q+1 := by omega
    rw [h0, h1, e0, e1]
    simp [m] <;> omega
  · have h0 : 2*q + demand s q % 2 = 2*q+1 := by omega
    have h1 : 2*q + (1 - demand s q % 2) = 2*q := by omega
    rw [h0, h1, e0, e1]
    simp [m] <;> omega

/-- The scan of an internal frame q ≥ 4 with room from the partner test
(word 39), with the cursor at sibling record d = done: either the range
runs out and q seeks again, or a partner matches, the pair record is
built and returns into the parent. -/
theorem scan_cut (c : CodeAt SignerLog.image 0x4f2c CapEngine.front)
    (hc : CodeAt SignerLog.image 0x3c54 CapEngine.helperCode) (H : MachineState → BitVec 256)
    {v : MachineState} {pend : Bool} (inv : Inv .ht2 q pend s)
    (ex : (pend || cursor s q != 0) = true) (path : Path s q) (inner : Inner .ht2 q) (q4 : 4 ≤ q)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) {d : Nat} (hd : done .ht2 s q = d)
    (hdr : d ≤ range (demand s q))
    (pv : v.pc = TopSeek.loc 0x4f2c 39) (hv : v.mem = s.mem) (rgv : Regs v)
    (x4v : v.getReg .x4 = addr q) (x13v : v.getReg .x13 = word s (addr q) 24)
    (x14v : v.getReg .x14 = w (demand s q % 2))
    (x16v : v.getReg .x16 = slot .ht2 (2*q + (1 - demand s q % 2)) d)
    (x20v : v.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2))
    (x22v : v.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q))) :
    ∃ k, k ≤ 4 * (range (demand s q) - d) + 5 ∧
      ((∃ t, Steps SignerLog.image v k k t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s + 4 * d ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 t n, d + 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image v (k + (1+12)) (k + (1+12)) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1 + (27+n)) (1 + (45+n)) t ∧
          n ≤ 7 * used .ht2 s q + 10 ∧ Ret .ht2 (q/2) t ∧
          ordinary .ht2 t + Tree.linear + 7 * used .ht2 s q + 4 * j = ordinary .ht2 s + 4 * d ∧
          blocks .ht2 t + 2 = blocks .ht2 s)) := by
  have cq : q < 512 := inner.2
  have hq : q < 1984 := by omega
  have frq : Frame .ht2 q := ⟨by omega, show q < 1024 by omega⟩
  have uc := pair_used inv ex inner
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hB : 2*q + (1 - demand s q % 2) < 1984 := by omega
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have roomb := (inv.filled _ frb).room
  have nbr := Geom.slot_nat .ht2 hB (i := range (demand s q)) (by omega)
  have nbd := Geom.slot_nat .ht2 hB (i := d) (by omega)
  have hib := Geom.listNat_high .ht2 hB
  have lmb := listNat_mod .ht2 (2*q + (1 - demand s q % 2))
  obtain ⟨t, k, rk, hk, out⟩ := LogHeap.Seek.Window.partners (cap_window c)
    (LogHeap.Seek.matchedMid (l := .ht2) (by intro h; cases h) (cap_words c)) pv
    (by rw [x4v]; exact span_addr hq) (range (demand s q) - d)
    (by rw [x16v]; unfold slot; exact ⟨by rw [nbd]; omega, by unfold MEMORY_BYTES; rw [nbd]; omega⟩)
    (by rw [x22v, x16v]; unfold slot; rw [nbr, nbd]; omega)
  refine ⟨k, hk, ?_⟩
  rcases out with ⟨_, pt, wr⟩ | ⟨i, hi, _, _, pt, wr, x17t, x18t⟩
  · obtain ⟨sk, po, pb⟩ := loop_exhaust inv ex path inner (by omega) (by rw [hd]; exact hdr)
      hv x4v x13v rgv pt wr
    rw [hd] at po
    exact Or.inl ⟨t, rk, sk, po, pb⟩
  have sa : TopSeek.stateAddr v = addr q + 24 := by unfold TopSeek.stateAddr; rw [x4v]
  have keepU : ∀ a, a ≠ addr q + 24 → t.getMem a = s.getMem a := fun a h => by
    rw [wr.keep a (by rw [sa]; exact h), mem_get hv]
  have x4t : t.getReg .x4 = addr q := wr.frame.trans x4v
  have rgt : Regs t := regs_keep rgv (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact wr.regs _ (by decide))
  have sv : TopSeek.slot v i = slot .ht2 (2*q + (1 - demand s q % 2)) (d + i) := by
    unfold TopSeek.slot; rw [x16v, slot_add hB (by omega)]
  have st := wr.stored
  rw [sa] at st
  have fin : ∀ a b, a < used .ht2 s (2*q) → b < used .ht2 s (2*q+1) →
      t.getReg .x17 = slot .ht2 (2*q) a → t.getReg .x18 = slot .ht2 (2*q+1) b →
      ∃ j s1 T n, d + 1 ≤ j ∧ j ≤ range (demand s q) ∧
        Steps SignerLog.image v (k + (1+12)) (k + (1+12)) s1 ∧
        s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
        Steps SignerLog.image (writeHash s1 (H s1)) (1 + (27+n)) (1 + (45+n)) T ∧
        n ≤ 7 * used .ht2 s q + 10 ∧ Ret .ht2 (q/2) T ∧
        ordinary .ht2 T + Tree.linear + 7 * used .ht2 s q + 4 * j = ordinary .ht2 s + 4 * d ∧
        blocks .ht2 T + 2 = blocks .ht2 s := by
    intro a b ha hb x17 x18
    have f0 := (inv.filled (2*q) ⟨by omega, show _ < 1024 by omega⟩).room
    have f1 := (inv.filled (2*q+1) ⟨by omega, show _ < 1024 by omega⟩).room
    obtain ⟨s1, T, n, r1, p1, g1, r2, nbd', pT, x4T, rgT, keepT, curT, hiT, lk16, lk20, old⟩ :=
      pair_chain c hc H pt x4t rgt inner q4 (inv.fixed q frq) (inv.filled q frq) room
        keepU (by omega) (by omega) x17 x18
    obtain ⟨w24, w28⟩ := step_word (curT.trans st)
    have ws := step_word (t := s) (p := addr q) (m := s.getMem (addr q + 24)) rfl
    have hdem : demand T q = demand s q := by
      unfold demand
      rw [w24, (WordMem.extractWord32_replaceWord32_other _ _).2, mem_get hv, ← ws.1]
    have hcur : cursor T q = slot .ht2 (2*q + (1 - demand s q % 2)) (d+i+1) := by
      unfold cursor
      rw [w28, (WordMem.extractWord32_replaceWord32_same _ _).2, sv, slot_next hB (by omega)]
      have := Geom.slot_nat .ht2 hB (i := d+i+1) (by omega)
      exact CapEngine.zext_trunc (by unfold slot; rw [this]; omega)
    obtain ⟨ret, phi, psi⟩ := ret_of_pair keepT inv ex path inner (by omega) (Or.inl q4) room hiT hdem
      (k := d+i+1) (by omega) (by omega) hcur (by omega) ha hb lk16 lk20 old pT x4T rgT
    rw [if_pos q4] at phi
    rw [hd] at phi
    exact ⟨d+i+1, s1, T, n, by omega, by omega, rk.trans r1, p1, g1, r2, nbd', ret, phi, psi⟩
  right
  rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m
  · have u0 : used .ht2 s (2*q) = demand s q / 2 + 1 := by have := uc.1; rw [m] at this; simpa using this
    have u1 : used .ht2 s (2*q+1) = range (demand s q) := by have := uc.2; rw [m] at this; simpa using this
    rw [x14v, m, show (w 0 != 0) = false from rfl] at x17t x18t
    simp only [Bool.false_eq_true, if_false] at x17t x18t
    rw [x20v, m, Nat.add_zero] at x17t
    rw [sv, m] at x18t
    exact fin _ _ (by omega) (by omega) x17t x18t
  · have u1 : used .ht2 s (2*q+1) = demand s q / 2 + 1 := by have := uc.1; rw [m] at this; simpa using this
    have u0 : used .ht2 s (2*q) = range (demand s q) := by have := uc.2; rw [m] at this; simpa using this
    rw [x14v, m, show (w 1 != 0) = true from rfl] at x17t x18t
    simp only [if_true] at x17t x18t
    rw [x20v, m] at x18t
    rw [sv, m, Nat.sub_self, Nat.add_zero] at x17t
    exact fin _ _ (by omega) (by omega) x17t x18t

/-- The whole return cut of an internal frame q ≥ 4 with room: either the
partner range runs out and q seeks again, or a partner matches, the pair
record is built and returns into the parent. -/
theorem ret_cut (c : CodeAt SignerLog.image 0x4f2c CapEngine.front)
    (hc : CodeAt SignerLog.image 0x3c54 CapEngine.helperCode) (H : MachineState → BitVec 256)
    (rt : Ret .ht2 q s) (q4 : 4 ≤ q) (room : used .ht2 s q + 1 ≤ capacity .ht2 q) :
    ∃ k, k ≤ 4 * range (demand s q) + 5 ∧
      ((∃ t, Steps SignerLog.image s ((6+9+1+3) + k) ((6+9+1+3) + k) t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 t n, 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image s ((6+9+1+3) + k + (1+12)) ((6+9+1+3) + k + (1+12)) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1 + (27+n)) (1 + (45+n)) t ∧
          n ≤ 7 * used .ht2 s q + 10 ∧ Ret .ht2 (q/2) t ∧
          ordinary .ht2 t + Tree.linear + 7 * used .ht2 s q + 4 * j = ordinary .ht2 s ∧
          blocks .ht2 t + 2 = blocks .ht2 s)) := by
  obtain ⟨v, rv, pv, hv, rgv, x4v, x13v, x14v, x16v, x20v, x22v⟩ := ret_entry c rt (by omega)
  obtain ⟨k, hk, out⟩ := scan_cut c hc H rt.inv rfl rt.path rt.inner q4 room (done_zero rt.fresh)
    (Nat.zero_le _) pv hv rgv x4v x13v x14v x16v x20v x22v
  refine ⟨k, by omega, ?_⟩
  rcases out with ⟨t, r, sk, po, pb⟩ | ⟨j, s1, t, n, j1, j2, r1, p1, g1, r2, nb, ret, phi, psi⟩
  · exact Or.inl ⟨t, rv.trans r, sk, by simpa using po, pb⟩
  · refine Or.inr ⟨j, s1, t, n, by omega, j2, ?_, p1, g1, r2, nb, ret, by simpa using phi, psi⟩
    rw [show (6+9+1+3) + k + (1+12) = (6+9+1+3) + (k + (1+12)) by omega]
    exact rv.trans r1

#print axioms scan_cut
#print axioms ret_cut

/-! ### The saved cursor -/

theorem other_val (hq : q < 992) (x : Word) :
    addr (2*q) + (((x &&& 1) <<< (6 : Nat)) ^^^ 64) = addr (2*q + (1 - x.toNat % 2)) := by
  rw [side_val]
  have aq := addr_nat (show 2*q ≤ 1984 by omega)
  unfold base at aq
  rcases Nat.mod_two_eq_zero_or_one x.toNat with m | m
  · rw [m, show ((w 0 <<< (6 : Nat)) ^^^ 64 : Word) = 64 by decide]
    have ab := addr_nat (show 2*q + (1 - 0) ≤ 1984 by omega)
    unfold base at ab
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, aq, ab, show (64 : Word).toNat = 64 from rfl]; omega
  · rw [m, show ((w 1 <<< (6 : Nat)) ^^^ 64 : Word) = 0 by decide]
    have ab := addr_nat (show 2*q + (1 - 1) ≤ 1984 by omega)
    unfold base at ab
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, aq, ab, show (0 : Word).toNat = 0 from rfl]; omega

/-- A seek at an internal nonroot frame q with room and a saved cursor at
sibling record d resumes the scan at the partner test in 28 steps,
writing nothing. -/
theorem saved_entry (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (sk : Seek .ht2 q s)
    (inner : Inner .ht2 q) (q2 : 2 ≤ q) (room : used .ht2 s q < capacity .ht2 q)
    (live : cursor s q ≠ 0) :
    ∃ v, Steps SignerLog.image s (6+9+9+1+3) (6+9+9+1+3) v ∧ v.pc = TopSeek.loc 0x4f2c 39 ∧
      v.mem = s.mem ∧ Regs v ∧
      v.getReg .x4 = addr q ∧ v.getReg .x13 = word s (addr q) 24 ∧
      v.getReg .x14 = w (demand s q % 2) ∧
      v.getReg .x16 = cursor s q ∧
      v.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2) ∧
      v.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q)) := by
  have cq : q < 512 := inner.2
  have hq : q < 1984 := by omega
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have frq : Frame .ht2 q := ⟨by omega, show q < 1024 by omega⟩
  have fx := sk.inv.fixed q frq
  have fl := sk.inv.filled q frq
  have hl := Geom.listNat_high .ht2 hq
  have ex : (false || cursor s q != 0) = true := by
    rw [Bool.false_or]; exact bne_iff_ne.mpr live
  have uc := pair_used sk.inv ex inner
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : 2*q + demand s q % 2 < 1984 := by omega
  have hb : 2*q + (1 - demand s q % 2) < 1984 := by omega
  have frc : Frame .ht2 (2*q + demand s q % 2) := ⟨by omega, show _ < 1024 by omega⟩
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have fxc := sk.inv.fixed _ frc
  have fxb := sk.inv.fixed _ frb
  have notTip : TopSeek.tip s = false := by
    unfold TopSeek.tip TopSeek.field
    rw [sk.frame, word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_pos (show q < count .ht2 / 2 from cq), left_val (by omega),
      CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [addr_nat (by omega)] at this
    unfold base at this
    simp at this
  have notRoot : TopSeek.root s = false := by
    unfold TopSeek.root
    rw [sk.frame, sk.inv.regs.root]
    apply beq_false_of_ne
    intro e
    have := congrArg BitVec.toNat e
    rw [aq, addr_nat (by decide)] at this; unfold base at this; omega
  have notFull : TopSeek.full s = false := by
    unfold TopSeek.full TopSeek.field
    have nk := Geom.slot_nat .ht2 hq fl.room
    rw [sk.frame, end_word hq fl, word_at hq, show (BitVec.ofNat 64 8 : Word) = 8 from rfl,
      fx.limit, CapEngine.zext_trunc (by rw [Geom.limit_nat .ht2 hq]; omega)]
    unfold BitVec.ult
    rw [nk, Geom.limit_nat .ht2 hq]
    simp
    omega
  obtain ⟨u, ru, pu, x4u, ku⟩ := LogHeap.Seek.seek (.inr ⟨by decide, cap_window c, cap_room c⟩)
    (by rw [sk.pc]; rfl) (by rw [sk.frame]; exact span_addr hq)
  rw [show TopSeek.seekCost s = 6 by simp [TopSeek.seekCost, notRoot, notFull],
    show LowerSeek.seekPC 0x4f2c s = 6 by simp [LowerSeek.seekPC, notRoot, notFull, notTip]] at *
  have hm := ku.mem
  have ru' : ∀ r, r ∉ TopSeek.scratch → u.getReg r = s.getReg r := fun r h => ku.regs r h
  have x4' : u.getReg .x4 = addr q := by rw [x4u]; exact sk.frame
  obtain ⟨a, ra, pa, ch⟩ := LogHeap.Seek.Window.join (cap_window c) pu
    (by rw [x4']; exact span_addr hq)
  have fld : ∀ o, TopSeek.field u o = word s (addr q) o := fun o => by
    unfold TopSeek.field; rw [x4']; unfold word; rw [mem_get hm]
  have isLive : TopSeek.live u = true := by
    unfold TopSeek.live; rw [fld]; exact bne_iff_ne.mpr live
  rw [show TopSeek.joinPC u = 24 by simp [TopSeek.joinPC, isLive],
    show TopSeek.joinCost u = 9 by simp [TopSeek.joinCost, isLive]] at *
  have hma : a.mem = s.mem := ch.mem.trans hm
  have ra' : ∀ r, r ∉ TopSeek.scratch → a.getReg r = s.getReg r := fun r h =>
    (ch.regs r h).trans (ru' r h)
  have leftq : word s (addr q) 16 = addr (2*q) := by
    rw [word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_pos (show q < count .ht2 / 2 from cq), left_val (by omega),
      CapEngine.zext_trunc (by rw [addr_nat (by omega)]; unfold base; omega)]
  have x4a : a.getReg .x4 = addr q := by
    rw [ch.frame, if_pos (by simp [isLive]), x4']
  have x9a : a.getReg .x9 = addr (2*q + demand s q % 2) := by
    rw [ch.drawn, TopSeek.draw, TopSeek.offset, TopSeek.side, fld, fld, leftq]
    exact draw_val (by omega) _
  have x8a : a.getReg .x8 = addr (2*q + (1 - demand s q % 2)) := by
    rw [ch.partner, TopSeek.other, TopSeek.offset, TopSeek.side, fld, fld, leftq]
    exact other_val (by omega) _
  have x13a : a.getReg .x13 = word s (addr q) 24 := by rw [ch.step, fld]
  have x14a : a.getReg .x14 = TopSeek.side (word s (addr q) 24) := by rw [ch.bit, fld]
  have x16a : a.getReg .x16 = cursor s q := by rw [ch.cursor, fld]; rfl
  have ba : TopSeek.batch a = false := by
    unfold TopSeek.batch; rw [ra' _ (by decide), sk.inv.regs.mode]; rfl
  obtain ⟨t, rtt, ptt, rg⟩ := LogHeap.Seek.Window.range (cap_window c) pa
    (by rw [x8a]; exact span_addr hb) (by rw [x9a]; exact span_addr hc)
  rw [show TopSeek.rowCost a = 9 by simp [TopSeek.rowCost, ba]] at rtt
  rw [show TopSeek.rowPC a = 38 by simp [TopSeek.rowPC, ba]] at ptt
  have hmt : t.mem = s.mem := rg.mem.trans hma
  have rt' : ∀ r, r ∉ TopSeek.scratch → t.getReg r = s.getReg r := fun r h =>
    (rg.regs r h).trans (ra' r h)
  have lnb := Geom.lists_nat .ht2 _ hb
  have dl := word_lt s (addr q) 24
  have dq : (word s (addr q) 24).toNat = demand s q := rfl
  have x20t : t.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2) := by
    rw [rg.drawPtr]
    unfold TopSeek.current TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x9a, x13a, word_mem hma, start_word hc fxc, disp_val dl, dq]
    rfl
  have x22t : t.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q)) := by
    rw [rg.stop]
    simp only [TopSeek.clipped, ba, Bool.false_and, Bool.false_eq_true, if_false]
    unfold TopSeek.limit TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x8a, x13a, x14a, word_mem hma, start_word hb fxb, disp_val dl, dq,
      TopSeek.side, side_shift, dq]
    unfold slot range
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have pc38 : t.pc = LogHeads.scanPC .ht2 := by rw [ptt]; rfl
  have call := LogHeads.scan_call pc38
  have roomc := (sk.inv.filled _ frc).room
  have nc := Geom.slot_nat .ht2 hc (i := demand s q / 2) (by omega)
  have lmc := listNat_mod .ht2 (2*q + demand s q % 2)
  have hlc := Geom.listNat_high .ht2 hc
  have deep := LogHeads.Scan.deeper LogHeads.Scan.scanSite (s := LogHeads.scanning .ht2 t) rfl
    (by
      rw [show (LogHeads.scanning .ht2 t).getReg .x20 = t.getReg .x20 from rfl, x20t]
      refine TopSeek.Span.load (size := 32) ⟨?_, ?_⟩ 24 (by decide) (by decide)
      · unfold slot; rw [nc]; omega
      · unfold slot MEMORY_BYTES; rw [nc]; omega)
    (by
      show t.getReg .x4 ≠ t.getReg .x6
      rw [rg.frame, x4a, rt' _ (by decide), sk.inv.regs.root]
      intro e
      have := congrArg BitVec.toNat e
      rw [aq, addr_nat (by decide)] at this; unfold base at this; omega)
  have rgt : Regs t := regs_keep sk.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact rt' _ (by decide))
  refine ⟨_, (((ru.trans ra).trans rtt).trans call).trans deep, ?_, hmt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((LogHeads.scanning .ht2 t).getReg .x1 &&& ~~~1#64) = TopSeek.loc 0x4f2c 39
    rw [show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
    decide
  · exact regs_keep rgt (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact scan_regs _ _ _ (by decide) (by decide))
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.frame, x4a]
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.step, x13a]
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.side, x14a, TopSeek.side, side_val]; rfl
  · rw [scan_regs _ _ _ (by decide) (by decide), rg.cursor, x16a]
  · rw [scan_regs _ _ _ (by decide) (by decide), x20t]
  · rw [scan_regs _ _ _ (by decide) (by decide), x22t]

#print axioms saved_entry

/-- The saved-cursor cut of an internal frame q ≥ 4 with room: the scan
resumes one past its last partner d = done and either runs out (q seeks
again) or matches and returns a pair record into the parent. -/
theorem saved_cut (c : CodeAt SignerLog.image 0x4f2c CapEngine.front)
    (hc : CodeAt SignerLog.image 0x3c54 CapEngine.helperCode) (H : MachineState → BitVec 256)
    (sk : Seek .ht2 q s) (inner : Inner .ht2 q) (q4 : 4 ≤ q)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) (live : cursor s q ≠ 0) :
    1 ≤ done .ht2 s q ∧ done .ht2 s q ≤ range (demand s q) ∧
    ∃ k, k ≤ 4 * (range (demand s q) - done .ht2 s q) + 5 ∧
      ((∃ t, Steps SignerLog.image s ((6+9+9+1+3) + k) ((6+9+9+1+3) + k) t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s + 4 * done .ht2 s q ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 t n, done .ht2 s q + 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image s ((6+9+9+1+3) + (k + (1+12))) ((6+9+9+1+3) + (k + (1+12))) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1 + (27+n)) (1 + (45+n)) t ∧
          n ≤ 7 * used .ht2 s q + 10 ∧ Ret .ht2 (q/2) t ∧
          ordinary .ht2 t + Tree.linear + 7 * used .ht2 s q + 4 * j =
            ordinary .ht2 s + 4 * done .ht2 s q ∧
          blocks .ht2 t + 2 = blocks .ht2 s)) := by
  have cq : q < 512 := inner.2
  have ex : (false || cursor s q != 0) = true := by
    rw [Bool.false_or]; exact bne_iff_ne.mpr live
  have uc := pair_used sk.inv ex inner
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have roomb := (sk.inv.filled _ frb).room
  obtain ⟨d, d1, dr, ed⟩ := sk.inv.saved q (by omega) inner live
  have hd := done_slot (l := .ht2) (show 2*q + 1 < 1984 by omega) (k := d) (by omega) ed live
  obtain ⟨v, rv, pv, hv, rgv, x4v, x13v, x14v, x16v, x20v, x22v⟩ :=
    saved_entry c sk inner (by omega) (by omega) live
  rw [ed] at x16v
  obtain ⟨k, hk, out⟩ := scan_cut c hc H sk.inv ex sk.path inner q4 room hd dr pv hv rgv
    x4v x13v x14v x16v x20v x22v
  refine ⟨by omega, by omega, k, by rw [hd]; exact hk, ?_⟩
  rw [hd]
  rcases out with ⟨t, r, skt, po, pb⟩ | ⟨j, s1, t, n, j1, j2, r1, p1, g1, r2, nb, ret, phi, psi⟩
  · exact Or.inl ⟨t, rv.trans r, skt, po, pb⟩
  · exact Or.inr ⟨j, s1, t, n, j1, j2, rv.trans r1, p1, g1, r2, nb, ret, phi, psi⟩

#print axioms saved_cut

/-! ### The code placements the cuts assume -/

theorem front_at : CodeAt SignerLog.image 0x4f2c CapEngine.front :=
  ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem helper_at : CodeAt SignerLog.image 0x3c54 CapEngine.helperCode :=
  ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms front_at
#print axioms helper_at

#print axioms inv_mem
#print axioms descend_cut
#print axioms path_mem

end Alias29.U2752.LogCap.View
