import SignLogBootJoins2752

/-! Both first-pass outcomes, the last four joins and the loaded walk.
See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

section
variable {im : Image} {b rb ra : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur cur' : Nat → Word} {p : Point}

def EarlyOffer (r t : MachineState) (ra : Word) : Prop :=
  ∃ v, TopCall.Returned v t ra 1 (TopCall.pair v) ∧ v.getReg .x2 = r.getReg .x2 ∧
    Paired v ∧ Records v ∧ InList v 2 (v.getReg .x17) ∧ InList v 3 (v.getReg .x18)

def LiveWalkEnd (b : Word) (r : MachineState) (M : Nat → Nat) (ra : Word)
    (t : MachineState) : Prop := Five b r M t ∨ EarlyOffer r t ra

theorem start_end_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) (free : ¬ Written r 0xb2000)
    {v : MachineState} {cur₀ : Nat → Word} (sv : Start b r M c st cur₀ v)
    (ag₀ : ∀ j, 2 ≤ j → cur₀ j = cur j) (path : BootEvents hash r v) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents hash r t) v (joinBlocks + beta c)
      (mu r p c st cur + walkStatic) := by
  obtain ⟨cur₁, snap, jo, ag⟩ := Snap.of_start sv rootReg ports outs above free
  have seg := Snap.toFive_writes seek tips twins batch comb hloc hash snap jo free rootReg ports path
  have hb := blocks_le (c := c)
  have ho := price_le (r := r) (st := st) (p := p) (c := c)
    (fun j hj => (ag j hj).trans (ag₀ j hj))
  exact (seg.bind (b' := 0) (o' := 0) (fun u hu => .next ⟨.inl hu.1, hu.2⟩)).weaken
    ((Nat.add_zero _).le.trans hb) ((Nat.add_zero _).le.trans ho)

#print axioms start_end_writes
end

section
variable {im : Image} {b rb ra : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur cur' : Nat → Word} {p : Point}

theorem walk_all_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j)
    (inv : Inv b r M p s c st cur) (path : BootEvents hash r s) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents hash r t) s (beta c + joinBlocks) (walkSlack + mu r p c st cur) := by
  refine Inv.run_cont_writes seek tips twins hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents hash r t) walkSlack joinBlocks ?_ _ p s c st cur
    le_rfl inv path
  intro t e bb hx matched pw
  obtain ⟨p, s', c, st, cur, n, inv, hbb, hmu, cases⟩ := hx
  rw [hbb]
  have ws : walkSlack = walkStatic + 28763 := rfl
  rcases cases with ⟨k, hp, _, _, keep, tpc, _, hn⟩ | ⟨k, i, hp, root, keep, tpc, at43, hi, _, hn⟩
  · rw [hp] at inv hmu
    obtain ⟨v, ex1, run, sv⟩ := start_of_full_writes (hash := hash) batch x28 inv keep tpc
    have tail := start_end_writes seek tips twins batch comb hloc hash rootReg ports outs above free
      (ra := ra) (p := .seek k) sv (fun _ _ => rfl) (ex1 _ pw)
    exact (LiveSegment.steps run tail).weaken (by omega) (by omega)
  · rw [hp] at inv hmu
    have rcv := inv.received k rfl
    have oth : c (otherChild 1 (st 1)) = owed (st 1) := by
      have := rcv.other; rw [root] at this; exact this
    have o2 : 2 ≤ otherChild 1 (st 1) := by unfold otherChild; omega
    have o3 : otherChild 1 (st 1) < 824 := by unfold otherChild; omega
    have bd := inv.heap.bound _ o2 o3
    have cs := cap_small (otherChild 1 (st 1))
    obtain ⟨v, ex1, run, tags, ro⟩ := Exit.root_offer_writes (hash := hash) seek tips hoff ctrl link free inv root keep tpc (matched tpc) at43 hi
    by_cases flag : t.getReg .x26 = 0
    · obtain ⟨w, run2, rt⟩ := RootOffer.selected ret ro flag
      exact (LiveSegment.steps run (LiveSegment.steps run2 (.next ⟨.inr ⟨v, rt, ro.regs .x2 (by decide),
        tags, ro.records, ro.left, ro.right⟩, (ex1 _ pw).read rt.mem⟩))).weaken
        (by omega) (by omega)
    · obtain ⟨w, ex2, run2, sv⟩ := start_of_restart_writes (hash := hash) batch ret hres x28 inv.shape ro flag
      have tail := start_end_writes seek tips twins batch comb hloc hash rootReg ports outs above free
        (ra := ra) (p := .resume k) sv (fun _ _ => rfl) (ex2 _ (ex1 _ pw))
      exact (LiveSegment.steps run (LiveSegment.steps run2 tail)).weaken (by omega)
        (by omega)

#print axioms walk_all_writes
end

section
variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}

theorem walk_from_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents hash r t) r 99730 975912094 := by
  have inv := Inv.start shape hc hst heap pc x4 x6 x7 ports
  have hb := beta_le c₀
  have hm := mu_le inv
  have w := walk_all_writes seek tips twins batch comb hloc ret hoff hres hash x28 ctrl link free x6 ports
    outs above inv .start
  rw [joinBlocks_eq, walkSlack_eq] at w
  exact w.weaken (by omega) (by omega)

#print axioms walk_from_writes
end

section
variable {im : Image} {b rb ra : Word} {r q s : MachineState} {M : Nat → Nat}
  {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

/-- Uniform price of the lazy part, including the last dispatch. -/
def lazyPrice (f : Nat) : Nat :=
  recSum (cap f) + stepSum (stepCap f) + 220 * stepCap f + 25

theorem JAt.lazyPrice_bound (h : JAt b r M b f c st cur q s) :
    jPot r f c st cur + 25 ≤ lazyPrice f := by
  have hx := h.stepOk f h.lo le_rfl
  have hj : joinCost r f (st f) (cur f) ≤ stepSum (stepCap f) + 220 * stepCap f := by
    by_cases lt : st f < stepCap f
    · have e := joinCost_le (r := r) (j := f) lt (cur f)
      unfold stepLeft at e
      omega
    · have eq : st f = stepCap f := by omega
      have z : cur f = 0 := by
        by_contra nz
        exact lt (h.curOk f h.lo le_rfl nz).1
      simp [joinCost, z, eq, stepLeft]
  unfold jPot recLeft lazyPrice
  omega

/-- The right child at the last join, together with the saved root fields. -/
theorem JAt.last_context (h : JAt b r M (TopSeek.loc b 159) 2 c st cur q s)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra)
    {g : HT3.Loop.Layout} (gf : g.f = (HT3Walk.frame 2).toNat) (ga : g.a = listStart q 2)
    (gd : g.d = outStart q 2) (gc : g.cap = cap 2) :
    ∃ n, n ≤ 7183 ∧ HT3.Last.Context s g ra (outStart q 3) n := by
  obtain ⟨ys, len, used, data, slots⟩ := (h.mem.done 3 (by decide) (by decide)).out
  have al := h.shape.listAlign 3 (by decide) (by decide)
  have top := h.top 3 (by decide) (by decide)
  have left : TopSeek.word s (HT3Walk.frame 1) 16 = HT3Walk.frame 2 := by
    rw [word_lo s _ 16 rfl rfl, lo32,
      h.heap.static h.shape (by decide : 1 ≤ 1) (by decide) 16 (by decide) (by decide)
        (by decide) (by decide)]
    have e := h.shape.left 1 le_rfl (by decide)
    rw [lo32, if_pos (by decide)] at e
    exact e
  have saved : TopCall.Saved s ra :=
    ⟨(h.regs .x3 (by decide)).trans ctrl, (h.heap.outside _ h.free).trans (h.link.trans link)⟩
  have out := h.mem.outW 3 (by decide) (by decide)
  refine ⟨ys.length, len.trans (cap_small _), gf, ?_, h.x6, saved, ?_, out, used, ?_, ?_⟩
  · rw [ga]; exact h.above 2 le_rfl (by decide)
  · change TopBatch.read s ((HT3Walk.frame 1).toNat + 16) = (HT3Walk.frame 2).toNat
    rw [read_frame s (by decide) 16 (by decide), left]
  · have sep := h.apart 2 3 le_rfl (by decide) (by decide)
    rw [gd, gc]
    unfold outStart
    omega
  · refine ⟨by unfold outStart; omega, by unfold outStart; omega, ?_⟩
    intro i hi
    obtain ⟨j, hj, eq⟩ := slots _ (Output.get data hi)
    change TopBatch.read s (outStart q 3 + 4*i) % 8 = 0 ∧
      TopBatch.read s (outStart q 3 + 4*i) + 32 ≤ 2^24
    rw [eq]
    constructor <;> omega

theorem JAt.last_batch_writes (code : HT3.Matched.Blocks im rb)
    (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M (TopSeek.loc b 159) 2 c st cur q s)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra) (hash : Hash) :
    ∃ t B O, ExtendsWrites hash s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ cap 2 ∧
      O ≤ combinePrice 2 ∧ t.getReg .x2 = r.getReg .x2 ∧ ∃ m n, m ≤ 7183 ∧ n ≤ 7183 ∧ HT3.Last.Ready t rb ra m n ∧ RootRows t m n := by
  obtain ⟨g, gf, ga, gr, gd, gc, kids, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := h.pc.trans hloc
  obtain ⟨t, ys, cc, o, ⟨bt,actual⟩, _, cyc, seg⟩ := HT3.FixedBatch.batchLive code pc inp hash
  obtain ⟨n, hn, ctx⟩ := h.last_context ctrl link gf ga gd gc
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound 2 le_rfl le_rfl (by decide)
  have sib := cap_sibling (j := 2) (by decide)
  have ext : ExtendsWrites hash s t := fun _ path =>
    path.batch (j := 2) le_rfl (by decide) gf (kids.trans (frame_nat (by decide))) gc
      (gr.le.trans bnd) code pc inp bt actual
  refine ⟨t, cc.blocks, o, ext, seg, by omega, ?_,
    (bt.regs .x2 (by decide)).trans (h.regs .x2 (by decide)), _, n,
    (survivors_le ys).trans (hy.trans (gc.le.trans (cap_small 2))), hn,
    HT3.Last.ready inp ctx bt, lastRows inp ctx bt⟩
  have s1 : HT3.Loop.setup g ≤ 11 := by unfold HT3.Loop.setup; split_ifs <;> omega
  have s2 : HT3.Loop.comparisons g ≤ (cap (2*2) + 1) * cap (2*2) := by
    unfold HT3.Loop.comparisons
    exact Nat.mul_le_mul (by omega) (by omega)
  have s3 : (7 * g.r + 16) * ys.length ≤ (7 * cap 2 + 16) * cap 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  have s4 : (7 * (g.r + g.cap) + 47) * cc.blocks ≤ (14 * cap 2 + 47) * cap 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold combinePrice
  omega

def AtScanOrReturned (hash : Hash) (rb ra : Word) (r t : MachineState) : Prop :=
  BootEvents hash r t ∧
    ((t.getReg .x2 = r.getReg .x2 ∧ ∃ m n : Nat, m ≤ 7183 ∧ n ≤ 7183 ∧
      HT3.Last.Ready t rb ra m n ∧ RootRows t m n) ∨ EarlyOffer r t ra)

#print axioms JAt.lazyPrice_bound
#print axioms JAt.last_context
#print axioms JAt.last_batch_writes

theorem five_prices :
    cap 5 + 2 * cap 4 + 2 * cap 3 + cap 2 + cap 2 = 33208 ∧
    combinePrice 5 + (lazyPrice 4 + combinePrice 4) +
      (lazyPrice 3 + combinePrice 3) + lazyPrice 2 + combinePrice 2 = 2698913883 := by
  decide +kernel

theorem Five.to_scan_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra)
    (hash : Hash) (cut : Five b r M s) (path : BootEvents hash r s) :
    LiveSegment im hash (AtScanOrReturned hash rb ra r) s 33208 2698913883 := by
  obtain ⟨c5, st5, cur5, q5, h5, _⟩ := cut
  obtain ⟨s4, B5, O5, ex5, seg5, hb5, ho5, h4⟩ :=
    h5.combine_writes comb hloc (by decide) hash
  obtain ⟨s3, c3, st3, cur3, q3, B4, O4, ex4, seg4, hb4, ho4, h3, _⟩ :=
    h4.frame_writes seek tips twins comb hloc (by decide) hash
  obtain ⟨s2, c2, st2, cur2, q2, B3, O3, ex3, seg3, hb3, ho3, h2, _⟩ :=
    h3.frame_writes seek tips twins comb hloc (by decide) hash
  change JAt b r M b 2 c2 st2 cur2 q2 s2 at h2
  obtain ⟨u, c', st', cur', L, U, exl, segl, hl, hu, at2, _, _⟩ :=
    JAt.lazy_writes seek tips twins hash _ c2 st2 cur2 s2 rfl h2
  obtain ⟨t, B2, O2, ex2, seg2, hb2, ho2, ready⟩ :=
    at2.last_batch_writes comb hloc ctrl link hash
  have endPath := ex2 r (exl r (ex3 r (ex4 r (ex5 r path))))
  have post : AtScanOrReturned hash rb ra r t := ⟨endPath, .inl ready⟩
  have sa := seg5.bind (final := Eq s3) (b' := B4) (o' := O4) (fun _ e => e ▸ seg4)
  have sb := sa.bind (final := Eq s2) (b' := B3) (o' := O3) (fun _ e => e ▸ seg3)
  have sc := sb.bind (final := Eq u) (b' := L) (o' := U) (fun _ e => e ▸ segl)
  have sd := sc.bind (final := Eq t) (b' := B2) (o' := O2) (fun _ e => e ▸ seg2)
  have hb := at2.heap.bound 2 le_rfl le_rfl (by decide)
  have hp4 : jPot r 4 c5 st5 cur5 + 25 ≤ lazyPrice 4 := h4.lazyPrice_bound
  have hp3 : jPot r 3 c3 st3 cur3 + 25 ≤ lazyPrice 3 := h3.lazyPrice_bound
  have hp2 := h2.lazyPrice_bound
  change B4 + c5 4 ≤ 2 * cap 4 at hb4
  change B3 + c3 3 ≤ 2 * cap 3 at hb3
  change O4 ≤ jPot r 4 c5 st5 cur5 + 25 + combinePrice 4 at ho4
  change O3 ≤ jPot r 3 c3 st3 cur3 + 25 + combinePrice 3 at ho3
  obtain ⟨blocks, ordinary⟩ := five_prices
  exact (sd.bind (final := AtScanOrReturned hash rb ra r) (b' := 0) (o' := 0)
    (fun _ e => .next (e ▸ post))).weaken (by omega) (by omega)

#print axioms five_prices
#print axioms Five.to_scan_writes
end

section
variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}

theorem walk_to_scan_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    LiveSegment im hash (AtScanOrReturned hash rb ra r) r 132938 3674825977 := by
  have pre := walk_from_writes seek tips twins batch comb hloc ret hoff hres hash
    shape hc hst heap pc x4 x6 x7 ports x28 ctrl link free outs above
  refine pre.bind (b' := 33208) (o' := 2698913883) ?_
  rintro t ⟨stop, path⟩
  rcases stop with cut | early
  · exact cut.to_scan_writes seek tips twins comb hloc ctrl link hash path
  · exact (LiveSegment.next (post := AtScanOrReturned hash rb ra r)
      (s := t) ⟨path, .inr early⟩).weaken (by decide) (by decide)

#print axioms walk_to_scan_writes
end

section
open HT3.Launch.Layout (walkStart walkCapacity walkHeap walkRegisters walkShape
  initialCount initialStep start roundtrip)
open HT3.Frames (addr capacity)
variable {im : Image} {r : MachineState} {seed : BitVec 128} {ra sp : Word} {h : Hash}

theorem loaded_used (a : HT3.Launch.Loaded .sign h seed ra sp r) {j : Nat} (lo : 2 ≤ j) (hi : j < 824) :
    TopBatch.read r (node j + 52) = start j + 64 * capacity j := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback j (by omega) hi
  have bounds := (allocation hi).2
  have base := HT3.Frames.addr_nat (j := j) (by omega)
  have nat : (addr j + 48).toNat = 0x92000 + 64*j + 48 := by
    rw [BitVec.toNat_add_of_lt (by rw [show (48 : Word).toNat = 48 by rfl]; omega),base] <;> rfl
  have ne : addr j + 48 ≠ addr 512 := by
    intro bad
    rw [bad,HT3.Frames.addr_nat (by decide)] at nat
    omega
  have ne' : addr j + 48 ≠ addr 256 + 24 := by
    intro bad
    rw [bad,show (addr 256 + 24).toNat = 0x96018 from rfl] at nat
    omega
  have same := (par.keep _ ne ne').trans (mem _ (by omega) (by omega))
  have eq : TopSeek.word r (addr j) 52 = TopSeek.word v (addr j) 52 := by
    rw [TopSeek.word, TopSeek.word, show alignToDword (BitVec.ofNat 64 52) = 48 from rfl, same]
  rw [readAt r hi, eq, TopSeek.word_eq_getWord32 (by omega)]
  rw (config := { transparency := .default }) [fields.used,outputWord,roundtrip (by omega)]
  rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem loaded_outs (a : HT3.Launch.Loaded .sign h seed ra sp r) : Outs r := by
  have pool := (walkHeap a).pool a
  constructor
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo]
    exact (pool j lo hi).2.1
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo]
    exact loaded_used a lo hi
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo, (pool j lo hi).2.2]
    omega
  · intro j k lo lt hi
    have e := HT3.Launch.Layout.mono (show j+1 ≤ k from lt)
    rw [start] at e
    rw [walkStart a (by omega) (by omega : j < 824), walkStart a (by omega) hi, walkCapacity lo]
    exact e
  · intro j lo hi
    rw [walkStart a (by omega) hi, walkCapacity lo]
    exact (allocation hi).2.trans (by decide)

theorem loaded_free (a : HT3.Launch.Loaded .sign h seed ra sp r) : ¬ Written r 0xb2000 := by
  rintro (port | ⟨j, _, hi, eq | eq⟩ | ⟨j, lo, hi, bounds⟩)
  · exact (by unfold portArea; decide : ¬ portArea 0xb2000) port
  · have e := congrArg BitVec.toNat eq
    rw [frame_nat (by omega)] at e
    change 0xb2000 = _ at e
    omega
  · have e := congrArg BitVec.toNat eq
    change (0xb2000 : Word).toNat = (frame j + BitVec.ofNat 64 24).toNat at e
    rw [frame_add_nat hi 24 (by decide)] at e
    change 0xb2000 = _ at e
    omega
  · have low := bounds.1
    rw [walkStart a (by omega) hi] at low
    exact (by decide : ¬ 0xc0000 ≤ (0xb2000 : Word).toNat) ((allocation hi).1.trans low)

theorem walk_loaded_writes (seek : CodeAt im 0x5a3c TopSeek.code)
    (tips : CodeAt im (TopSeek.loc 0x5a3c 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc 0x5a3c 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc 0x5a3c 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im 0x5808) (ret : TopCall.Code im 0x5808)
    (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    LiveSegment im h (AtScanOrReturned h 0x5808 ra r) r 132938 3674825977 := by
  obtain ⟨x4, x6, x7, ports, _, _⟩ := walkRegisters a
  refine walk_to_scan_writes (c₀ := initialCount) (st₀ := initialStep)
    seek tips twins batch comb (by decide) ret (by decide) (by decide) h
    (walkShape a) (fun _ => rfl) (fun _ => rfl) (walkHeap a) a.pc x4 x6 x7 ports
    a.last a.initial.1.control.link.ctrl a.link (loaded_free a) (loaded_outs a) ?_
  intro j lo hi
  rw [walkStart a (by omega) hi]
  exact (allocation hi).1

#print axioms loaded_used
#print axioms loaded_outs
#print axioms loaded_free
#print axioms walk_loaded_writes
end

end Alias29.U2752.SignerLog.HT3Walk
