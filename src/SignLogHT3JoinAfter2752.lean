import SignLogHT3JoinInput2752
import HT3LoopFull2752

/-!
After the combine at join `f` (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase
design", "At full"). Given worker 9's `Loop.Batch` result at the layout of `JAt.input`, the walk
is at the seek of frame `f-1` in mode one. `JAt (f-1)` holds against the snapshot taken there.
Frame `f` is now finished: COMPLETE stays at `c f` records, the output points into list `f`
below `2·cap f`, and END is at most `START + 64·cap f`.

* `dword_halves`, `frame_dword` : a 64-bit word from its two 32-bit reads.
* `History.form` : the combine's items point at records of list `f`.
* `JAt.after` : the transfer.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b rb : Word} {r q s t : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem dword_halves (a b : Word) (lo : extractWord32 a 0 = extractWord32 b 0)
    (hi : extractWord32 a 1 = extractWord32 b 1) : a = b := by
  have l := congrArg BitVec.toNat lo
  have h := congrArg BitVec.toNat hi
  simp [extractWord32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at l h
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  omega

theorem frame_dword {j : Nat} (hj : j < 824) (d : Nat) (hd : d + 4 < 64)
    (ha : alignToDword (BitVec.ofNat 64 d) = BitVec.ofNat 64 d)
    (hb : byteOffset (BitVec.ofNat 64 d) / 4 = 0)
    (ha' : alignToDword (BitVec.ofNat 64 (d+4)) = BitVec.ofNat 64 d)
    (hb' : byteOffset (BitVec.ofNat 64 (d+4)) / 4 = 1)
    (lo : TopBatch.read t ((frame j).toNat + d) = TopBatch.read s ((frame j).toNat + d))
    (hi : TopBatch.read t ((frame j).toNat + (d+4)) = TopBatch.read s ((frame j).toNat + (d+4))) :
    t.getMem (frame j + BitVec.ofNat 64 d) = s.getMem (frame j + BitVec.ofNat 64 d) := by
  rw [read_frame t hj d (by omega), read_frame s hj d (by omega), word_lo t _ d ha hb,
    word_lo s _ d ha hb] at lo
  rw [read_frame t hj (d+4) (by omega), read_frame s hj (d+4) (by omega),
    word_hi t _ (d+4) d ha' hb', word_hi s _ (d+4) d ha' hb'] at hi
  unfold lo32 at lo; unfold hi32 at hi
  rw [toNat_zext32, toNat_zext32] at lo hi
  exact dword_halves _ _ (BitVec.eq_of_toNat_eq lo) (BitVec.eq_of_toNat_eq hi)

theorem mem_survivors' {ys : TopBatch.Items} {p : Nat} (h : p ∈ TopBatch.survivors ys) :
    ∃ v, (p, v) ∈ ys := by
  induction ys with
  | nil => simp [TopBatch.survivors] at h
  | cons y rest ih =>
    obtain ⟨x, v⟩ := y
    simp only [TopBatch.survivors] at h
    split_ifs at h with hv
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, by simp⟩
      · obtain ⟨v', hv'⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv'⟩
    · obtain ⟨v', hv'⟩ := ih h; exact ⟨v', List.mem_cons_of_mem _ hv'⟩

theorem survivors_le (ys : TopBatch.Items) : (TopBatch.survivors ys).length ≤ ys.length := by
  induction ys with
  | nil => simp [TopBatch.survivors]
  | cons y rest ih =>
    obtain ⟨x, v⟩ := y
    simp only [TopBatch.survivors]
    split_ifs <;> simp <;> omega

theorem History.form {g : HT3.Loop.Layout} {p m n : Nat} {u t : MachineState} {xs ys : TopBatch.Items}
    {cc : ExecCost} (tr : HT3.Loop.History im b g p m n u xs t ys cc) :
    (∀ x ∈ xs, ∃ i, x.1 = g.a + 32 * i) → ∀ y ∈ ys, ∃ i, y.1 = g.a + 32 * i := by
  induction tr with
  | finish => exact id
  | turn pc live run action rest ih =>
    intro h0
    apply ih
    cases action with
    | reuse live q lt prev hit =>
      intro x hx
      simp only [TopBatch.Next.extend, TopBatch.singleton, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h0 x hx
      · exact ⟨_, rfl⟩
    | _ => exact h0
  | insert pc live pair call a reply saved cost rest ih =>
    intro h0
    apply ih
    intro x hx
    simp only [HT3.Loop.refresh, HT3.Loop.flag, List.mem_append, List.mem_map,
      List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · exact h0 y hy
    · exact ⟨_, rfl⟩

theorem kept_batch : ∀ i ∈ jkept, i ∉ TopCombine.scratch ++ HT3.Loop.changed := by decide

theorem Done.reref {j n : Nat} (h : Done q t j n) (e : listStart t j = listStart q j) :
    Done t t j n := by
  obtain ⟨ys, len, used, data, slots⟩ := h.out
  refine ⟨by rw [e]; exact h.complete, ys, len, ?_, ?_, fun p hp => by rw [e]; exact slots p hp⟩
  · unfold outStart at used ⊢; rw [e]; exact used
  · unfold outStart at data ⊢; rw [e]; exact data

/-- The walk after the combine at `f` is at the seek of `f-1`. -/
theorem JAt.after (h : JAt b r M (TopSeek.loc b 159) f c st cur q s) (f3 : 3 ≤ f)
    {g : HT3.Loop.Layout} {p mm : Nat} {ys : TopBatch.Items} {cc : ExecCost}
    (gf : g.f = (frame f).toNat) (ga : g.a = listStart q f) (gr : g.r = c f)
    (gd : g.d = outStart q f) (gc : g.cap = cap f)
    (bt : HT3.Loop.Batch im rb g p mm s t ys cc)
    (seekEq : TopBatch.seek (TopCombine.loc rb 300) = b) :
    JAt b r M b (f-1) c st cur t t := by
  have lo := h.lo; have hf := h.hi
  have FN (j : Nat) (hj : j < 824) : (frame j).toNat = 0x92000 + 64*j := frame_nat (by omega)
  have fF := FN f (by omega)
  have aboveF := h.above f (by omega) (by omega)
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have un (z : Nat) (v : z % 4 = 0) (vz : z + 4 ≤ 2^24) (pk : 0x2060 ≤ z) (n4 : z ≠ g.f+4)
      (n44 : z ≠ g.f+44) (n52 : z ≠ g.f+52) (aw : z < g.a ∨ g.d + 4*g.cap ≤ z) :
      TopBatch.read t z = TopBatch.read s z :=
    bt.unchanged z ⟨v, vz⟩ (.inr pk) n4 n44 n52 aw
  have fr (j : Nat) (hj : j < 824) (off : Nat) (ho : off < 64) (o4 : off % 4 = 0)
      (nf : j ≠ f ∨ (off ≠ 4 ∧ off ≠ 44 ∧ off ≠ 52)) :
      TopBatch.read t ((frame j).toNat + off) = TopBatch.read s ((frame j).toNat + off) := by
    have fj := FN j hj
    exact un _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (.inl (by omega))
  have ls (j : Nat) (a : 1 ≤ j) (hj : j < 824) : listStart t j = listStart q j := by
    have e := fr j hj 0 (by decide) (by decide) (by omega)
    rw [Nat.add_zero, read_start t hj, read_start s hj] at e
    rw [e, h.heap.start j a hj]
  have le_ (j : Nat) (hj : j < 824) (ne : j ≠ f) : listEnd t j = listEnd s j := by
    have e := fr j hj 4 (by decide) (by decide) (.inl ne)
    rw [read_end t hj, read_end s hj] at e
    exact e
  have wd (j : Nat) (hj : j < 824) (ne : j ≠ f) (off : Nat) (ho : off < 64) (o4 : off % 4 = 0) :
      TopSeek.word t (frame j) off = TopSeek.word s (frame j) off := by
    have e := fr j hj off ho o4 (.inl ne)
    rw [read_frame t hj off ho, read_frame s hj off ho] at e
    exact BitVec.eq_of_toNat_eq e
  have gq (j : Nat) (a : 1 ≤ j) (hj : j < 824) (d : Nat) (hd : d = 8 ∨ d = 16 ∨ (d = 40 ∧ j ≠ f)) :
      t.getMem (frame j + BitVec.ofNat 64 d) = q.getMem (frame j + BitVec.ofNat 64 d) := by
    have st := h.heap.static h.shape a hj d (by omega) (by omega) (by omega) (by omega)
    rw [← st]
    rcases hd with rfl | rfl | ⟨rfl, ne⟩
    · exact frame_dword hj 8 (by decide) rfl rfl rfl rfl
        (fr j hj 8 (by decide) (by decide) (by omega)) (fr j hj 12 (by decide) (by decide) (by omega))
    · exact frame_dword hj 16 (by decide) rfl rfl rfl rfl
        (fr j hj 16 (by decide) (by decide) (by omega)) (fr j hj 20 (by decide) (by decide) (by omega))
    · exact frame_dword hj 40 (by decide) rfl rfl rfl rfl
        (fr j hj 40 (by decide) (by decide) (.inl ne)) (fr j hj 44 (by decide) (by decide) (.inl ne))
  -- the shape against the new snapshot
  have shape : Shape t M := by
    have sh := h.shape
    refine ⟨fun j a b' => by rw [ls j (by omega) b']; exact sh.listLo j a b',
      fun j a b' => by rw [ls j (by omega) b']; exact sh.listAlign j a b',
      fun j a b' => by rw [ls j (by omega) b']; exact sh.listTop j a b',
      fun j k a b' c' => by rw [ls j (by omega) (by omega), ls k (by omega) c']; exact sh.apart j k a b' c',
      fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_⟩
    · have l := sh.limit j a b'
      unfold lo32 at l ⊢
      rw [show frame j + 8 = frame j + BitVec.ofNat 64 8 from rfl] at l ⊢
      rw [gq j (by omega) b' 8 (.inl rfl), ls j (by omega) b']; exact l
    · have l := sh.left j a b'
      unfold lo32 at l ⊢
      rw [show frame j + 16 = frame j + BitVec.ofNat 64 16 from rfl] at l ⊢
      rw [gq j a b' 16 (.inr (.inl rfl))]; exact l
    · have l := sh.parent j a b'
      unfold hi32 at l ⊢
      rw [show frame j + 16 = frame j + BitVec.ofNat 64 16 from rfl] at l ⊢
      rw [gq j (by omega) b' 16 (.inr (.inl rfl))]; exact l
    · have l := sh.modulus j a b'
      refine ⟨l.1, ?_⟩
      have l2 := l.2
      unfold hi32 at l2 ⊢
      rw [show frame j + 8 = frame j + BitVec.ofNat 64 8 from rfl] at l2 ⊢
      rw [gq j a (by omega) 8 (.inl rfl)]; exact l2
    · have l := sh.nodes j a b'
      unfold lo32 at l ⊢
      rw [show frame j + 40 = frame j + BitVec.ofNat 64 40 from rfl] at l ⊢
      rw [gq j (by omega) b' 40 (.inr (.inr ⟨rfl, by omega⟩))]; exact l
  -- the heap below f
  have heap : HeapUpTo (f-1) t t c st cur := by
    refine ⟨fun _ _ _ => rfl, fun j a b' c' => ?_, fun j a b' c' => h.heap.bound j a (by omega) c',
      fun j a b' c' => ?_, fun j a b' c' => ?_, fun _ _ => rfl⟩
    · rw [le_ j c' (by omega), h.heap.finish j a (by omega) c', ls j (by omega) c']
    · rw [wd j (by omega) (by omega) 24 (by decide) (by decide)]
      exact h.heap.step j a (by omega) c'
    · rw [wd j (by omega) (by omega) 28 (by decide) (by decide)]
      exact h.heap.cursor j a (by omega) c'
  -- frame f is finished
  have doneF : Done t t f (c f) := by
    obtain ⟨u, dd, st0, tr, _⟩ := bt.trace
    have form := History.form tr (by simp)
    have cmp := bt.completeEq
    rw [gf, ga, gr] at cmp
    refine ⟨by rw [ls f (by omega) (by omega)]; exact cmp, TopBatch.survivors ys,
      (survivors_le ys).trans (gc ▸ bt.size), ?_, ?_, fun x hx => ?_⟩
    · have u1 := bt.used
      rw [gf, gd] at u1
      unfold outStart at u1 ⊢; rw [ls f (by omega) (by omega)]; exact u1
    · have o1 := bt.output
      rw [gd] at o1
      unfold outStart at o1 ⊢; rw [ls f (by omega) (by omega)]; exact o1
    · obtain ⟨v, hv⟩ := mem_survivors' hx
      obtain ⟨i, hi⟩ := form _ hv
      obtain ⟨_, _, top32, _⟩ := bt.current x v hv
      simp only at hi
      rw [gd] at top32; rw [ga] at hi
      unfold outStart at top32
      refine ⟨i, by omega, by rw [ls f (by omega) (by omega)]; exact hi⟩
  have mem : JMem t t (f-1) c := by
    refine ⟨fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_,
      fun j a b' => ?_⟩
    · rw [fr j b' 48 (by decide) (by decide) (by omega), h.mem.outW j a b']
      unfold outStart; rw [ls j (by omega) b']
    · have e := h.mem.fresh j a (by omega)
      rw [fr j (by omega) 52 (by decide) (by decide) (.inl (by omega)),
        fr j (by omega) 56 (by decide) (by decide) (.inl (by omega))]
      unfold outStart at e ⊢; rw [ls j (by omega) (by omega)]; exact e
    · by_cases e : j = f
      · subst e; exact doneF
      · have fj : f < j := by omega
        apply Done.reref _ (ls j (by omega) b')
        have fJ := FN j b'
        have apj := h.apart f j (by omega) fj b'
        have tj := h.top j (by omega) b'
        have aj := h.shape.listAlign j (by omega) b'
        apply (h.mem.done j fj b').transport
        intro x hx
        rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
        · exact fr j b' 44 (by decide) (by decide) (.inl e)
        · exact fr j b' 52 (by decide) (by decide) (.inl e)
        · unfold outStart
          exact un _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (.inr (by rw [gd, gc]; unfold outStart; omega))
    · by_cases e : j = f
      · subst e
        have en := bt.endEq
        rw [gf, ga, gr] at en
        have hb := bt.blocks
        rw [gc] at hb
        rw [← read_end t (by omega), en, ls j (by omega) (by omega)]
        omega
      · rw [le_ j b' e, ls j (by omega) b']; exact h.mem.ends j (by omega) b'
    · by_cases e : j = f
      · subst e; exact bnd
      · exact h.mem.bound j (by omega) b'
  -- registers
  have x6 : t.getReg .x6 = frame 1 :=
    (bt.regs .x6 (by decide)).trans h.x6
  have wf : TopBatch.w (g.f - 64) = frame (f-1) := by
    apply BitVec.eq_of_toNat_eq
    rw [gf, w_nat (by omega), FN (f-1) (by omega)]; omega
  have nr : ¬ (TopBatch.w (g.f - 64) = t.getReg .x6) := by
    rw [wf, x6]; exact frame_ne_one (by omega) (by omega)
  -- the link and free word
  have freeT : ¬ Written t 0xb2000 := by
    intro hw; apply h.free
    rcases hw with pa | fa | ⟨j, a, b', la⟩
    · exact .inl pa
    · exact .inr (.inl fa)
    · refine .inr (.inr ⟨j, a, b', ?_⟩)
      unfold listArea at la ⊢; rw [← ls j (by omega) b']; exact la
  have linkT : t.getMem 0xb2000 = r.getMem 0xb2000 := by
    have l1 := un 0xb2000 (by decide) (by decide) (by decide) (by rw [gf]; omega) (by rw [gf]; omega)
      (by rw [gf]; omega) (.inl (by rw [ga]; omega))
    have l2 := un 0xb2004 (by decide) (by decide) (by decide) (by rw [gf]; omega) (by rw [gf]; omega)
      (by rw [gf]; omega) (.inl (by rw [ga]; omega))
    have d := dword_halves _ _ (BitVec.eq_of_toNat_eq l1) (BitVec.eq_of_toNat_eq l2)
    rw [show alignToDword (TopBatch.w 0xb2000) = (0xb2000 : Word) from rfl] at d
    rw [d, h.heap.outside _ h.free, h.link]
  refine ⟨?_, ?_, ?_, by omega, by omega, heap, shape, fun j k a b' c' => ?_, fun j a b' => ?_,
    fun j a b' => ?_, mem, fun i hi => (bt.regs i ((kept_batch i hi))).trans (h.regs i hi),
    h.rootReg, h.ports, fun j a b' => (ls j a b').trans (h.start j a b'), freeT, linkT,
    fun j a b' => h.stepOk j a (by omega), fun j a b' => h.curOk j a (by omega),
    fun j a b' => h.low j a (by omega)⟩
  · rw [bt.pc, if_neg nr, seekEq]
  · rw [bt.mode, if_neg nr]
  · rw [bt.cursor, wf]
  · rw [ls j (by omega) (by omega), ls k (by omega) c']; exact h.apart j k a b' c'
  · rw [ls j (by omega) b']; exact h.top j a b'
  · rw [ls j (by omega) b']; exact h.above j a b'

#print axioms History.form
#print axioms JAt.after

end Alias29.U2752.SignerLog.HT3Walk
