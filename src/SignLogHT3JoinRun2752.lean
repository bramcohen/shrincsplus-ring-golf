import SignLogHT3JoinInput2752
import HT3LoopFull2752
import SignLogHT3FixedBatch2752
import HT3LoopAmortized2752
import SignLogHT3BatchTipStart2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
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

  have heap : HeapUpTo (f-1) t t c st cur := by
    refine ⟨fun _ _ _ => rfl, fun j a b' c' => ?_, fun j a b' c' => h.heap.bound j a (by omega) c',
      fun j a b' c' => ?_, fun j a b' c' => ?_, fun _ _ => rfl⟩
    · rw [le_ j c' (by omega), h.heap.finish j a (by omega) c', ls j (by omega) c']
    · rw [wd j (by omega) (by omega) 24 (by decide) (by decide)]
      exact h.heap.step j a (by omega) c'
    · rw [wd j (by omega) (by omega) 28 (by decide) (by decide)]
      exact h.heap.cursor j a (by omega) c'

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

  have x6 : t.getReg .x6 = frame 1 :=
    (bt.regs .x6 (by decide)).trans h.x6
  have wf : TopBatch.w (g.f - 64) = frame (f-1) := by
    apply BitVec.eq_of_toNat_eq
    rw [gf, w_nat (by omega), FN (f-1) (by omega)]; omega
  have nr : ¬ (TopBatch.w (g.f - 64) = t.getReg .x6) := by
    rw [wf, x6]; exact frame_ne_one (by omega) (by omega)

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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def combinePrice (f : Nat) : Nat :=
  21 + 8 * ((cap (2*f) + 1) * cap (2*f)) + (7 * cap f + 16) * cap f +
    (14 * cap f + 47) * cap f + 17 * cap f

theorem JAt.combine (code : HT3.Matched.Blocks im rb)
    (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M (TopSeek.loc b 159) f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t B O, FixedSegment im hash (Eq t) s B O ∧ B ≤ cap f ∧ O ≤ combinePrice f ∧
      JAt b r M b (f-1) c st cur t t := by
  have hf := h.hi
  obtain ⟨g, gf, ga, gr, gd, gc, _, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := by rw [h.pc, hloc]
  obtain ⟨t, ys, cc, o, bt, _, cyc, seg⟩ := HT3.FixedBatch.batch code pc inp hash
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have sib := cap_sibling hf
  have seekEq : TopBatch.seek (TopCombine.loc rb 300) = b := by rw [← hloc, seek_loc]
  refine ⟨t, cc.blocks, o, seg, by omega, ?_, h.after f3 gf ga gr gd gc bt seekEq⟩
  have s1 : HT3.Loop.setup g ≤ 11 := by unfold HT3.Loop.setup; split_ifs <;> omega
  have s2 : HT3.Loop.comparisons g ≤ (cap (2*f) + 1) * cap (2*f) := by
    unfold HT3.Loop.comparisons
    exact Nat.mul_le_mul (by omega) (by omega)
  have s3 : (7 * g.r + 16) * ys.length ≤ (7 * cap f + 16) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  have s4 : (7 * (g.r + g.cap) + 47) * cc.blocks ≤ (14 * cap f + 47) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold combinePrice
  omega

theorem JAt.frame (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M b f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t c' st' cur' q' B O, FixedSegment im hash (Eq t) s B O ∧ B + c f ≤ 2 * cap f ∧
      O ≤ jPot r f c st cur + 25 + combinePrice f ∧
      JAt b r M b (f-1) c' st' cur' q' t ∧
      ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j := by
  obtain ⟨u, c', st', cur', B₁, O₁, seg₁, hb₁, ho₁, hu, same, _⟩ :=
    JAt.lazy code tips twins hash _ c st cur s rfl h
  obtain ⟨t, B₂, O₂, seg₂, hb₂, ho₂, ht⟩ := hu.combine comb hloc f3 hash
  have bnd := hu.heap.bound f (by have := hu.lo; omega) le_rfl (by have := hu.hi; omega)
  refine ⟨t, c', st', cur', t, B₁ + B₂, O₁ + O₂, seg₁.bind (fun v e => e ▸ seg₂), by omega,
    by omega, ht, same⟩

def downPrice (r : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  (∑ j ∈ Finset.Ico 6 (f+1), (jPot r j c st cur + 25 + combinePrice j)) + (jPot r 5 c st cur + 25)

def downBlocks (f : Nat) (c : Nat → Nat) : Nat :=
  (∑ j ∈ Finset.Ico 6 (f+1), (2 * cap j - c j)) + (cap 5 - c 5)

theorem downBlocks_congr {f : Nat} {c c' : Nat → Nat} (same : ∀ j, j ≤ f → c' j = c j) (h5 : 5 ≤ f) :
    downBlocks f c' = downBlocks f c := by
  unfold downBlocks
  rw [same 5 (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).2
    rw [same j (by omega)]

theorem downPrice_congr {f : Nat} {c st c' st' : Nat → Nat} {cur cur' : Nat → Word}
    (same : ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) (h5 : 5 < f) :
    downPrice r (f-1) c' st' cur' = downPrice r (f-1) c st cur := by
  unfold downPrice jPot
  have e5 := same 5 (by omega)
  rw [e5.1, e5.2.1, e5.2.2]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  have ej := same j (by omega)
  rw [ej.1, ej.2.1, ej.2.2]

theorem JAt.down (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) :
    ∀ d f (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState), f = 5 + d →
      JAt b r M b f c st cur q s →
      ∃ t c' st' cur' q' B O, FixedSegment im hash (Eq t) s B O ∧ B ≤ downBlocks f c ∧
        O ≤ downPrice r f c st cur ∧ JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
        (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5)) := by
  intro d
  induction d with
  | zero =>
    intro f c st cur q s hf h
    obtain rfl : f = 5 := by omega
    obtain ⟨t, c', st', cur', B, O, seg, hb, ho, ht, same, fin⟩ :=
      JAt.lazy code tips twins hash _ c st cur s rfl h
    rw [← (same 10 (by omega)).1, ← (same 11 (by omega)).1] at fin
    have bnd := ht.heap.bound 5 (by omega) le_rfl (by omega)
    refine ⟨t, c', st', cur', q, B, O, seg, ?_, ?_, ht, fin⟩
    · unfold downBlocks; simp; omega
    · unfold downPrice; simp; omega
  | succ d ih =>
    intro f c st cur q s hf h
    obtain ⟨u, c', st', cur', q', B₁, O₁, seg₁, hb₁, ho₁, hu, same⟩ :=
      h.frame code tips twins comb hloc (by omega) hash
    obtain ⟨t, c'', st'', cur'', q'', B₂, O₂, seg₂, hb₂, ho₂, ht, fin⟩ :=
      ih (f-1) c' st' cur' q' u (by omega) hu
    have pc := downPrice_congr (r := r) same (by omega)
    have sp : downPrice r f c st cur = downPrice r (f-1) c st cur +
        (jPot r f c st cur + 25 + combinePrice f) := by
      unfold downPrice
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    have bc := downBlocks_congr (f := f-1) (c := c) (c' := c') (fun j hj => (same j (by omega)).1) (by omega)
    have sb : downBlocks f c = downBlocks (f-1) c + (2 * cap f - c f) := by
      unfold downBlocks
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    refine ⟨t, c'', st'', cur'', q'', B₁ + B₂, O₁ + O₂, seg₁.bind (fun v e => e ▸ seg₂), ?_, ?_,
      ht, fin⟩
    · rw [sb, ← bc]; omega
    · rw [sp, ← pc]; omega
end
section
open RiscvZkvm.Rv64
variable {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Snap.toJAt (h : Snap b r M 411 c st cur q s)
    (full : ∀ j, 411 < j → j < 824 → c j = cap j) (free : ¬ Written r 0xb2000)
    (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (jo : JoinsOk r c st cur) :
    JAt b r M b 411 c st cur q s := by
  have freeQ : ¬ Written q 0xb2000 := by
    intro hw; apply free
    rcases hw with pa | fa | ⟨j, a, b', la⟩
    · exact .inl pa
    · exact .inr (.inl fa)
    · refine .inr (.inr ⟨j, a, b', ?_⟩)
      unfold listArea at la ⊢; rw [← h.start j (by omega) b']; exact la
  refine ⟨h.pc, h.mode, h.ptr, by decide, by decide,
    ⟨h.heap.start, fun j a _ c' => h.heap.finish j a c', fun j a _ c' => h.heap.bound j a c',
      fun j a _ c' => h.heap.step j a c', fun j a _ c' => h.heap.cursor j a c', h.heap.outside⟩,
    h.shape, h.apart, h.top, h.above,
    ⟨h.outW, h.fresh, fun j a b' => by rw [full j a b']; exact h.done j a b',
      fun j a b' => ?_, fun j a b' => h.heap.bound j (by omega) b'⟩,
    fun i hi => h.regs i (jkept_kept i hi), rootReg, ports, h.start, freeQ, ?_,
    fun j a b' => (jo j a (by omega)).1, fun j a b' => (jo j a (by omega)).2.1,
    fun j a b' => (jo j a (by omega)).2.2⟩
  · have e := h.heap.finish j (by omega) b'
    have bd := h.heap.bound j (by omega) b'
    rw [e]; omega
  · rw [← h.heap.outside _ freeQ, h.link]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def Five (b : Word) (r : MachineState) (M : Nat → Nat) (t : MachineState) : Prop :=
  ∃ c' st' cur' q', JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
    (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5))

theorem JoinsOk.grow {c' : Nat → Nat} (h : JoinsOk r c st cur) (le : ∀ j, j < 824 → c j ≤ c' j) :
    JoinsOk r c' st cur := by
  intro j lo hj
  obtain ⟨a, b', l⟩ := h j lo hj
  refine ⟨a, fun hy => ?_, l⟩
  obtain ⟨lt, i, i1, i2, i3, e⟩ := b' hy
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  exact ⟨lt, i, i1, i2, i3.trans (le _ o3), e⟩

theorem downPrice_low {f : Nat} {c' : Nat → Nat} (same : ∀ j, j ≤ f → c' j = c j) (h5 : 5 ≤ f) :
    downPrice r f c' st cur = downPrice r f c st cur := by
  unfold downPrice jPot
  rw [same 5 (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).2
    rw [same j (by omega)]

theorem Snap.toFive (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (h : Snap b r M 823 c st cur q s) (jo : JoinsOk r c st cur)
    (free : ¬ Written r 0xb2000) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) :
    FixedSegment im hash (Five b r M) s (tipBlocks 823 c + downBlocks 411 c)
      (tipPrice 823 c + downPrice r 411 c st cur) := by
  refine Snap.tips seek tips twins batch hash (Five b r M) (downBlocks 411 c)
    (downPrice r 411 c st cur) c ?_ 823 c q s h (fun _ _ => rfl) (fun j a b' => by omega)
  intro c' q' u hu hc hfull
  have grow : ∀ j, j < 824 → c j ≤ c' j := fun j hj => by
    by_cases lo : j < 412
    · rw [hc j lo]
    · rw [hfull j (by omega) hj]
      by_cases two : 2 ≤ j
      · exact h.heap.bound j two hj
      · omega
  have ja := hu.toJAt hfull free rootReg ports (jo.grow grow)
  obtain ⟨t, c'', st'', cur'', q'', B, O, seg, hB, hO, jt, fin⟩ :=
    JAt.down seek tips twins comb hloc hash 406 411 c' st cur q' u rfl ja
  rw [downPrice_low (fun j hj => hc j (by omega)) (by omega)] at hO
  rw [downBlocks_congr (fun j hj => hc j (by omega)) (by omega)] at hB
  exact (seg.bind (b' := 0) (o' := 0) (fun v e => .next (e ▸ ⟨c'', st'', cur'', q'', jt, fin⟩))).weaken
    (by omega) (by omega)
end
#print axioms Snap.toFive
end Alias29.U2752.SignerLog.HT3Walk
