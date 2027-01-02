import HT3DiscloseBank

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
section
open RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
variable {s : MachineState} {f d k : Nat} {x : Node} {es : List Node}

def base (f d : Nat) := packHdr0 0 KIND_F_HT 3 f d 0 0

theorem header_eq (hf : f < 412) (hd : d < 22)
    (leaf : s.getReg .x4 = BitVec.ofNat 64 f) (digit : s.getReg .x9 = BitVec.ofNat 64 d) :
    LeafPoly.header s = base f d := by
  have lo : (BitVec.ofNat 64 f <<< (16 : Nat)) ||| BitVec.ofNat 64 0x3000 =
      BitVec.ofNat 64 (0x3000 + f*2^16) :=
    (BitVec.or_comm _ _).trans (bv_or_shift_eq_add (by decide) (by decide) (by omega))
  have hi : BitVec.ofNat 64 (0x3000 + f*2^16) ||| (BitVec.ofNat 64 d <<< (28 : Nat)) =
      BitVec.ofNat 64 (0x3000 + f*2^16 + d*2^28) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have eq : BitVec.ofNat 64 (0x3000 + f*2^16 + d*2^28) = base f d := by
    unfold base packHdr0
    apply congrArg (BitVec.ofNat 64)
    unfold KIND_F_HT
    omega
  rw [LeafPoly.header, leaf, digit]
  exact (congrArg (fun a => a ||| (BitVec.ofNat 64 d <<< (28 : Nat))) lo).trans (hi.trans eq)

def pair (d k : Nat) (es : List Node) : Node × Node :=
  if d < 13 then (0,0) else Top.foldPair es (d-13) (41-k)

def bits (x y z : Node) : Word :=
  BitVec.ofNat 64 (nodeHiBit x) ||| (BitVec.ofNat 64 (nodeHiBit y) <<< (1 : Nat)) |||
    (BitVec.ofNat 64 (nodeHiBit z) <<< (2 : Nat))

private theorem bits_eq (x y z : Node) :
    bits x y z = BitVec.ofNat 64 (hiMaskOf [x,y,z]) := by
  have hm : hiMaskOf [x,y,z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [bits,hm]
  unfold nodeHiBit
  split <;> split <;> split <;> rfl

structure Packet (s : MachineState) (x : Node) (p : Node × Node) : Prop where
  lo : s.getReg .x13 = nodeLo0 x
  mid : s.getReg .x14 = nodeLo1 x
  high : s.getReg .x15 = bits x p.1 p.2
  left0 : s.getMem 0x2020 = nodeLo0 p.1
  left1 : s.getMem 0x2028 = nodeLo1 p.1
  right0 : s.getMem 0x2030 = nodeLo0 p.2
  right1 : s.getMem 0x2038 = nodeLo1 p.2

private theorem same_query {a b : Nat → Word} (same : ∀ j < 8, a j = b j) :
    mkQuery 1 le_rfl a = mkQuery 1 le_rfl b := by
  have eq : packWords (8*1) a = packWords (8*1) b := by
    apply BitVec.eq_of_toNat_eq
    rw [packWords_toNat,packWords_toNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [same i (Finset.mem_range.mp hi)]
  unfold mkQuery
  rw [eq]

private theorem plain_eq (f d k : Nat) (x : Node) :
    wireF 3 0 f d k x = wireFold 3 0 f d k x (0,0) := by
  apply same_query
  intro j hj
  interval_cases j
  · have eq : hiMaskOf [x,0,0] = hiMaskOf [x] := by
      simp [hiMaskOf, nodeHiBit]
    change packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x]) =
      packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x,0,0])
    rw [eq]
  all_goals rfl

private theorem packed {p : Node × Node} (a : Packet s x p)
    (hdr : s.getReg .x30 = base f d) (st : s.getReg .x29 = BitVec.ofNat 64 k)
    (hk : k < 128) :
    packet s 0 = packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x,p.1,p.2]) := by
  have lim : hiMaskOf [x,p.1,p.2] < 2^24 := by
    have small : hiMaskOf [x,p.1,p.2] < 8 := by
      have eq : hiMaskOf [x,p.1,p.2] =
          nodeHiBit x + 2 * nodeHiBit p.1 + 4 * nodeHiBit p.2 := by simp [hiMaskOf]; ring
      rw [eq]
      have := nodeHiBit_lt2 x
      have := nodeHiBit_lt2 p.1
      have := nodeHiBit_lt2 p.2
      omega
    omega
  change (s.getReg .x15 <<< (40 : Nat)) ||| (s.getReg .x29 <<< (33 : Nat)) |||
    s.getReg .x30 = _
  rw [a.high, bits_eq, hdr, base, st, BitVec.or_comm _ (packHdr0 _ _ _ _ _ _ _),
    BitVec.or_comm _ (BitVec.ofNat 64 k <<< (33 : Nat)), ← BitVec.or_assoc,
    packHdr0_or_step _ _ _ _ _ hk, packHdr0_or_hiMask _ _ _ _ _ _ lim]

theorem Packet.query (a : Packet s x (pair d k es))
    (hdr : s.getReg .x30 = base f d) (st : s.getReg .x29 = BitVec.ofNat 64 k)
    (tree : s.getMem 0x2008 = 0) (hk : k < 128) :
    mkQuery 1 le_rfl (packet s) = Top.stepQuery f d k es x := by
  have eq : Top.stepQuery f d k es x = wireFold 3 0 f d k x (pair d k es) := by
    unfold Top.stepQuery pair
    split
    · exact plain_eq _ _ _ _
    · rfl
  rw [eq]
  apply same_query
  intro j hj
  interval_cases j
  · exact packed a hdr st hk
  · exact tree
  · exact a.lo
  · exact a.mid
  · exact a.left0
  · exact a.left1
  · exact a.right0
  · exact a.right1
end
section
open RiscvZkvm.Rv64 OracleComp
variable {s t : MachineState} {d j k : Nat} {x : Node} {es : List Node}

def End (s : MachineState) (j : Nat) (x : Node) : Prop :=
  s.getMem (endpointAddr j) = nodeLo0 x ∧
  s.getMem (endpointAddr j + 8) = nodeLo1 x ∧
  s.getMem (endpointAddr j + 16) = BitVec.ofNat 64 (nodeHiBit x)

structure Ends (s : MachineState) (d : Nat) (es : List Node) : Prop where
  length : es.length = d
  get : ∀ j < d, End s j (es.getD j 0)

theorem Ends.keep (a : Ends s d es) (hd : d ≤ 22)
    (frame : ∀ p : Word, 0x6000 ≤ p.toNat → p.toNat < 0x6000 + 24*d →
      t.getMem p = s.getMem p) : Ends t d es := by
  refine ⟨a.length, ?_⟩
  intro j hj
  have b := endpoint_nat (show j < 22 by omega)
  rw [End, frame, frame, frame]
  · exact a.get j hj
  all_goals
    try simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl,
      show (16 : Word).toNat = 16 from rfl]
    try rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def readPair (es : List Node) (j : Nat) : Node × Node :=
  (es.getD j 0, if j = 12 then 0 else es.getD (j+1) 0)

private theorem pair_eq (i : Fin 9) (hk : k < 42) (es : List Node) :
    pair (13+i.val) k es = readPair es (Fold.firstIndex i k) := by
  have schedule : Top.visits i.val (41-k) = Fold.pick i k :=
    Top.visits_eq i ⟨41-k, by omega⟩
  have left : Fold.firstIndex i k =
      if Fold.pick i k < 7 then 2*Fold.pick i k else 13 + 2*(Fold.pick i k-7) := rfl
  rw [pair, if_neg (by omega), Nat.add_sub_cancel_left, Top.foldPair, schedule, readPair]
  rw [← left]
  simp only [(Fold.earlier i k).2.2]

private theorem following (a : End s (j+1) x) :
    s.getMem (endpointAddr j + 24) = nodeLo0 x ∧
    s.getMem (endpointAddr j + 32) = nodeLo1 x ∧
    s.getMem (endpointAddr j + 40) = BitVec.ofNat 64 (nodeHiBit x) := by
  have addr : endpointAddr (j+1) = endpointAddr j + 24 := by
    rw [endpointAddr,endpointAddr,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add]
    rfl
  rw [End,addr,BitVec.add_assoc,BitVec.add_assoc] at a
  exact a

private theorem of_load (load : Fold.Loaded s t j) (node : NodeRegs s .x13 .x14 .x15 x)
    (ends : Ends s d es) (left : j < d) (right : j ≠ 12 → j+1 < d) :
    Packet t x (readPair es j) := by
  obtain ⟨first,second,high⟩ := ends.get j left
  refine ⟨(load.regs _ (by decide)).trans node.1,
    (load.regs _ (by decide)).trans node.2.1,?_,load.left0.trans first,load.left1.trans second,
    ?_,?_⟩
  · rw [load.mask, Fold.combined, Fold.firstHigh, node.2.2, high, readPair, bits]
    by_cases pad : j = 12
    · rw [if_pos pad, if_pos pad]
      simp only [show BitVec.ofNat 64 (nodeHiBit 0) <<< (2 : Nat) = 0#64 by decide,
        BitVec.or_zero]
    · rw [if_neg pad, if_neg pad, (following (ends.get _ (right pad))).2.2]
  · rw [load.right0,readPair]
    by_cases pad : j = 12
    · rw [if_pos pad,if_pos pad]; rfl
    · rw [if_neg pad,if_neg pad,(following (ends.get _ (right pad))).1]
  · rw [load.right1,readPair]
    by_cases pad : j = 12
    · simp only [if_pos pad,show nodeLo1 0 = (0 : Word) by decide]
    · rw [if_neg pad,if_neg pad,(following (ends.get _ (right pad))).2.1]

theorem Packet.absorb (i : Fin 9) (hk : k < 42)
    (load : Fold.Loaded s t (Fold.firstIndex i k))
    (node : NodeRegs s .x13 .x14 .x15 x) (ends : Ends s (13+i.val) es) :
    Packet t x (pair (13+i.val) k es) := by
  rw [pair_eq i hk]
  exact of_load load node ends (Fold.earlier i k).1 (Fold.earlier i k).2.1

def Pad (s : MachineState) :=
  ∀ a ∈ [0x2020,0x2028,0x2030,0x2038], s.getMem a = 0

theorem Packet.plain (hd : d < 13) (node : NodeRegs s .x13 .x14 .x15 x) (pad : Pad s) :
    Packet s x (pair d k es) := by
  rw [pair, if_pos hd]
  refine ⟨node.1,node.2.1,?_,pad 0x2020 (by decide),pad 0x2028 (by decide),
    pad 0x2030 (by decide),pad 0x2038 (by decide)⟩
  rw [node.2.2, bits]
  change _ = _ ||| 0#64 ||| 0#64
  rw [BitVec.or_zero, BitVec.or_zero]
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {s t u : MachineState} {f d k : Nat} {x : Node} {es : List Node} {h : Hash}

def Protected (d : Nat) (p : Word) :=
  p.toNat = 0x2008 ∨ (d < 13 ∧ 0x2020 ≤ p.toNat ∧ p.toNat < 0x2040) ∨
    (0x6000 ≤ p.toNat ∧ p.toNat < 0x6210)

structure Context (s : MachineState) (f d : Nat) (es : List Node) : Prop where
  baseReg : s.getReg .x30 = base f d
  tree : s.getMem 0x2008 = 0
  pad : d < 13 → Pad s
  ends : Ends s d es

theorem Context.keep (a : Context s f d es) (hd : d < 22)
    (hdr : t.getReg .x30 = s.getReg .x30)
    (frame : ∀ p, Protected d p → t.getMem p = s.getMem p) : Context t f d es := by
  refine ⟨hdr.trans a.baseReg,(frame 0x2008 (.inl (by decide))).trans a.tree,?_,
    a.ends.keep hd.le ?_⟩
  · intro small p hp
    rw [frame, a.pad small p hp]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact .inr (.inl ⟨small,by decide,by decide⟩)
  · intro p lo hi
    exact frame _ (.inr (.inr ⟨lo,by omega⟩))

private theorem store_frame {j : Nat} (w : Written s t j) (hj : j < 389340)
    (p : Word) (hp : Protected d p) : t.getMem p = s.getMem p := by
  have b := low_nat hj
  have c := low8_nat hj
  have z := high_nat hj
  have aligned := alignToDword_toNat (high j)
  unfold Protected at hp
  exact w.frame _ (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

theorem route_packet {m : Mode} (pc : s.pc = m.test + 4) (hd : d < 22)
    (hk : k < LeafMark.last d) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (dst : s.getReg .x10 = 0x2000)
    (buf : s.getReg .x28 = 0x6000) (ctx : Context s f d es)
    (node : NodeRegs s .x13 .x14 .x15 x) :
    ∃ u c, Steps m.image s (2 + Retained.extra d k) c u ∧ u.pc = m.header ∧
      RegsPreserved Fold.changed s u ∧ Context u f d es ∧ Packet u x (pair d k es) ∧
      ∀ a, Retained.Bank a → u.getMem a = s.getMem a := by
  obtain ⟨t,run,atT,regs,mem⟩ := select_run (m := m) pc digit hd
  have next := ctx.keep (t := t) hd (regs _ (by decide)) (fun p _ => mem p)
  have value : NodeRegs t .x13 .x14 .x15 x :=
    ⟨(regs _ (by decide)).trans node.1, (regs _ (by decide)).trans node.2.1,
      (regs _ (by decide)).trans node.2.2⟩
  by_cases small : d < 13
  · rw [if_pos small] at atT
    rw [Retained.extra, dif_neg (by omega)]
    exact ⟨t,_,run,atT,regs.mono (by decide),next,
      Packet.plain small value (next.pad small),fun p _ => mem p⟩
  · rw [if_neg small] at atT
    let i : Fin 9 := ⟨d-13,by omega⟩
    have ix : 13+i.val = d := by change 13+(d-13) = d; omega
    have limit : k < 42 := by unfold LeafMark.last at hk; split at hk <;> omega
    obtain ⟨u,tu,atU,load⟩ := Fold.select_pair i limit atT
      (by rw [ix,regs _ (by decide),digit]) ((regs _ (by decide)).trans st)
      ((regs _ (by decide)).trans dst) ((regs _ (by decide)).trans buf)
    rw [Retained.extra,dif_pos (show 13 ≤ d ∧ d < 22 by omega)]
    refine ⟨u,_,run.trans tu,atU,regs.trans load.regs (by decide) (by decide),
      next.keep hd (load.regs _ (by decide)) ?_,?_,?_⟩
    · intro p hp
      exact load.frame _ (by unfold Protected at hp; omega)
    · rw [← ix]
      exact Packet.absorb i limit load value (ix.symm ▸ next.ends)
    · intro p hp
      have := hp.1
      exact (load.frame p (by omega)).trans (mem p)

structure AtMark (s : MachineState) (f d k : Nat) (es : List Node) (x : Node) : Prop where
  ready : Ready .sign s f d k
  ctx : Context s f d es
  node : NodeRegs s .x13 .x14 .x15 x

theorem prepare (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ u, Retained.Trace h s u (6 + (2 + Retained.extra d k)) ∧
      u.pc = Mode.sign.header ∧ Ports u ∧ u.getReg .x29 = BitVec.ofNat 64 k ∧
      Context u f d es ∧ Packet u x (pair d k es) ∧
      HT3Disclose.Stored u (LeafMark.index f d k) x := by
  have r := a.ready
  obtain ⟨t,run,pc,_,regs,w⟩ := mark r.pc hf hd hk.le r.step r.stop r.ptr
  rw [if_neg hk.ne] at pc
  have ctx := a.ctx.keep hd (regs _ (by decide)) (store_frame w (index_lt hf hd hk.le))
  obtain ⟨u,_,path,atU,ru,cu,packet,mem⟩ := route_packet pc hd hk
    ((regs _ (by decide)).trans r.digit) ((regs _ (by decide)).trans r.step)
    ((regs _ (by decide)).trans r.ports.input) ((regs _ (by decide)).trans r.ends) ctx
    ⟨(regs _ (by decide)).trans a.node.1,(regs _ (by decide)).trans a.node.2.1,
      (regs _ (by decide)).trans a.node.2.2⟩
  have pre : RegsPreserved [.x6,.x15,.x20,.x21,.x22,.x24] s u :=
    regs.trans ru (by decide) (by decide)
  have ports : Ports u := ⟨(pre _ (by decide)).trans r.ports.mode,
    (pre _ (by decide)).trans r.ports.input,(pre _ (by decide)).trans r.ports.len,
    (pre _ (by decide)).trans r.ports.output,(pre _ (by decide)).trans r.ports.radix⟩
  refine ⟨u,(Retained.ordinary run).trans (Retained.ordinary path),atU,ports,(pre _ (by decide)).trans r.step,
    cu,packet,HT3Disclose.stored_iff.mpr ?_⟩
  exact (Retained.same mem (index_lt hf hd hk.le)).trans
    ((Retained.changed w).trans (HT3Disclose.live_eq a.node))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
open HT3Disclose (Stored stored_iff)
variable {s t u : MachineState} {f d k : Nat} {x : Node} {es : List Node} {h : Hash}

def advance (h : Hash) (f d k : Nat) (es : List Node) (x : Node) :=
  chainNodeOf (h (Top.stepQuery f d k es x))

theorem answer_packet {m : Mode} (pc : s.pc = m.header) (ports : Ports s)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (ctx : Context s f d es)
    (pkt : Packet s x (pair d k es)) (hd : d < 22) (hk : k < 128) (h : Hash) :
    ∃ t, Runs m h s t 19 (7+ORACLE_QUERY_RISCV_CYCLES+14) 1 ∧ t.pc = m.mark ∧
      t.getReg .x29 = s.getReg .x29 + 1 ∧ RegsPreserved scratch s t ∧ Context t f d es ∧
      NodeRegs t .x13 .x14 .x15 (advance h f d k es x) ∧ Retained.Kept s t := by
  obtain ⟨u,su,atU,op,p,valid,query,regs,mem⟩ := header_tree pc ports
  have blocks : (hashInput u).blocks = 1 := by rw [query,mkQuery_blocks]
  have call : Runs m h u (writeHash u (h (hashInput u))) 1 ORACLE_QUERY_RISCV_CYCLES 1 := by
    intro fuel
    rw [execute_hash fuel op p.mode valid,evalWithAnswerFn_bind,evalWithAnswerFn_map,
      blocks,Nat.mul_one]
    rfl
  obtain ⟨t,ut,pc,step,value,rt,mt⟩ := answer_run atU p (h (hashInput u))
  refine ⟨t,LeafAll.join (LeafAll.join (LeafAll.steps su) call) (LeafAll.steps ut),pc,
    by rw [step,regs _ (by decide)],regs.trans rt (by decide) (by decide),
    ctx.keep hd ((rt _ (by decide)).trans (regs _ (by decide))) ?_,?_,
    Retained.Kept.of_frame ?_⟩
  · intro a ha
    unfold Protected at ha
    exact (mt _ (by omega)).trans (mem _ (by omega))
  · rw [query,pkt.query ctx.baseReg st ctx.tree hk] at value
    exact FoldRound.Represents.parts value
  · intro a ha
    have := ha.1
    exact (mt _ (by omega)).trans (mem _ (by omega))

theorem round (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t, Retained.Range h s t (LeafMark.index f d k) (LeafMark.index f d (k+1))
        (Retained.price d k) ∧
      AtMark t f d (k+1) es (advance h f d k es x) ∧ Stored t (LeafMark.index f d k) x := by
  obtain ⟨u,path,pc,ports,st,ctx,pkt,stored⟩ := prepare a hf hd hk h
  have limit : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨t,ut,_,_,_,ct,node,kept⟩ := answer_packet pc ports st ctx pkt hd limit h
  obtain ⟨v,ready,range⟩ := Retained.round a.ready hf hd hk h
  have trace := path.trans (m := 19) ⟨_,_,ut⟩
  rw [show 6 + (2 + Retained.extra d k) + 19 = Retained.price d k by
    unfold Retained.price; omega] at trace
  have eq := trace.unique range.trace
  subst v
  refine ⟨t,range,⟨ready,ct,node⟩,?_⟩
  rw [stored_iff,kept _ (index_lt hf hd hk.le)]
  exact stored_iff.mp stored

theorem terminal (a : AtMark s f d (LeafMark.last d) es x)
    (hf : f < 412) (hd : d < 22) (h : Hash) :
    ∃ t, Retained.Range h s t (LeafMark.index f d (LeafMark.last d))
        (LeafMark.index f (d+1) 0) 15 ∧
      Stored t (LeafMark.index f d (LeafMark.last d)) x ∧ End t d x := by
  obtain ⟨u,su,pc,_,regs,e⟩ := mark a.ready.pc hf hd le_rfl
    a.ready.step a.ready.stop a.ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,_,_,_,lo,mid,high,mem⟩ := endpoint pc
    ((regs _ (by decide)).trans a.ready.digit) hd ((regs _ (by decide)).trans a.ready.ends)
  have keep : Retained.Kept u t := by
    apply Retained.Kept.of_frame
    intro p hp
    have low := hp.1
    have addr := endpoint_nat hd
    apply mem p
    · exact ne_of_apply_ne BitVec.toNat (by omega)
    · apply ne_of_apply_ne BitVec.toNat
      rw [BitVec.toNat_add, addr, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · apply ne_of_apply_ne BitVec.toNat
      rw [BitVec.toNat_add, addr, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨w,range⟩ := Retained.terminal_mark a.ready hf hd h
  have trace : Retained.Trace h s t 15 := Retained.ordinary (su.trans ut)
  have eq := trace.unique range.trace
  subst w
  refine ⟨t,range,stored_iff.mpr ?_,lo.trans ((regs _ (by decide)).trans a.node.1),
    mid.trans ((regs _ (by decide)).trans a.node.2.1),
    high.trans ((regs _ (by decide)).trans a.node.2.2)⟩
  exact (keep _ (index_lt hf hd le_rfl)).trans ((Retained.changed e).trans (HT3Disclose.live_eq a.node))
end
#print axioms answer_packet
#print axioms round
#print axioms terminal
end Alias29.U2752.Signer.HT3Marks
