import Uniform2752JoinLeafFlags

/-! LeafDet, part one: two leaf runs agree chain by chain.

The two runs may differ in the selected-leaf flag (`difference`, read from `chosen l`), which
gates only the mark stores at 0x800000.. and their step counts.  So the agreement below never
mentions x6, x24 or the mark buffer, and each relational lemma takes one flag per run.

* `turn_spec`: one round, rerun through the copied header and answer blocks (private in
  LowerLeafHash) and pinned to the trace's state by `det`.  The new x13-x15 represent
  `result (h (mkQuery (packet w)))`, where `w` is the state at the header, and `w` is described
  by the state at the mark: registers, the tree word at 0x2008, and the packet words 4-7
  (unchanged in plain chains, loaded from earlier endpoints in fold chains).
* `MAgree d`: agreement at a mark: x13-x15, x30, 0x2008, the packet words 4-7, and the
  endpoints of chains below `d`.  `turn_agree` and `marks_agree` keep it through the rounds.
* `CAgree n d`: agreement at a chain start: the first `n` coefficient words, x4, x27, 0x2008
  and the endpoints below `d`.  `chain_agree` passes from chain `d` to `d+1` and `via_agree`
  through all chains, so the two runs end a leaf with the same endpoints.
-/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Signer.Scan.Attached (Layer)
open LeafMark (Ports scratch endpointAddr endpoint_nat)
open All
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

variable {l : Layer} {h : Hash} {s u : MachineState} {d : Nat}

private def back' : Layer → Result | .ht1 => back1.res | _ => back0.res

private theorem header_run' (pc : s.pc = hashPC l) (ports : Ports s) :
    ∃ u, Steps Signer.image s 7 7 u ∧ u.pc = hashPC l + 28 ∧
      fetch Signer.image u = some (.base .ECALL) ∧ Ports u ∧ hashArgumentsValid u = true ∧
      hashInput u = mkQuery 1 le_rfl (LeafMark.packet s) ∧ RegsPreserved [.x15,.x20] s u ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2020 ≤ a.toNat ∨ a.toNat = 0x2008 → u.getMem a = s.getMem a := by
  have hc : CodeAt Signer.image (hashPC l) LeafMark.headerCode := by
    have sub := CodeAt.sub (hash_at l) 0 7 (by cases l <;> decide)
    rw [BitVec.add_zero] at sub
    exact sub
  have ok : LeafMark.pack.res.obligs s := by
    simp only [Result.obligs,LeafMark.pack.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ports.input]
    decide
  let u := LeafMark.pack.res.st.toState s (LeafMark.pack.res.pc.eval s + (hashPC l - 4096))
  have r : Steps Signer.image s 7 7 u := symRun_reloc LeafMark.pack rfl hc s pc ok
  have here : u.pc = hashPC l + 28 := bv_reloc_eq _ _ _ rfl
  have p : Ports u := ⟨ports.mode,ports.input,ports.len,ports.output,ports.radix⟩
  have mem (a : Word) : u.getMem a =
      if a = s.getReg .x10 + 24 then s.getReg .x14 else
      if a = s.getReg .x10 + 16 then s.getReg .x13 else
      if a = s.getReg .x10 + 0 then LeafMark.packet s 0 else s.getMem a := rfl
  rw [ports.input] at mem
  refine ⟨u,r,here,(CodeAt.fetch_at (hash_at l) 7 _ rfl u here).trans decode_ecall,p,?_,?_,
    SymState.regsPreserved (st := LeafMark.pack.res.st) rfl s _,?_⟩
  · rw [hashArgumentsValid,p.input,p.len,p.output]
    decide
  · apply hashInput_eq_mkQuery u 0x2000 1 le_rfl (LeafMark.packet s) p.input p.len (by decide) (by decide)
    intro j hj
    rw [mem]
    interval_cases j <;> rfl
  · intro a ha
    rw [mem,if_neg (by rintro rfl; revert ha; decide),if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide)]

private theorem answer_run' (pc : u.pc = hashPC l + 28) (ports : Ports u) (a : BitVec 256) :
    ∃ v, Steps Signer.image (writeHash u a) 11 14 v ∧ v.pc = markPC l ∧
      v.getReg .x29 = u.getReg .x29 + 1 ∧ LeafMark.live v (FoldRound.result a) ∧
      RegsPreserved scratch u v ∧
      ∀ w : Word, w.toNat < 0x2040 ∨ 0x2060 ≤ w.toNat → v.getMem w = u.getMem w := by
  let b := writeHash u a
  have next : b.pc = hashPC l + 32 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have dest : b.getReg .x12 = 0x2040 := ports.output
  have ok : (back' l).obligs b := by
    cases l <;> simp only [back',Result.obligs,back0.res,back1.res,Oblig.all,
      Oblig.holds,Addr.eval,E.eval,dest] <;> decide
  let v := (back' l).st.toState b ((back' l).pc.eval b + (hashPC l + 32 - 4096))
  have r : Steps Signer.image b 11 14 v := by
    have sub := CodeAt.sub (hash_at l) 8 11 (by cases l <;> decide)
    cases l with
    | ht0 | ht2 => exact symRun_reloc back0 rfl sub b next ok
    | ht1 => exact symRun_reloc back1 rfl sub b next ok
  have answer : b.getMem (b.getReg .x12) = a.extractLsb' 0 64 ∧
      b.getMem (b.getReg .x12 + 8) = a.extractLsb' 64 64 ∧
      b.getMem (b.getReg .x12 + 16) = a.extractLsb' 128 64 := by
    rw [dest]
    unfold b writeHash
    rw [ports.output]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨v,r,by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_⟩
  · let q := rv64_remu (b.getMem (b.getReg .x12 + 16)) (b.getReg .x26)
    have repr : FoldRound.Represents (b.getMem (b.getReg .x12))
        ((((b.getMem (b.getReg .x12 + 8)) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))
        (q >>> (7 : Nat)) (FoldRound.result a) := by
      unfold q
      rw [answer.1,answer.2.1,answer.2.2,show b.getReg .x26 = 131 from ports.radix]
      exact FoldRound.result_rep a
    cases l <;> exact repr
  · have keep : RegsPreserved scratch b v :=
      SymState.regsPreserved (st := (back' l).st) (by cases l <;> decide) b _
    intro x hx
    exact (keep x hx).trans (by cases x <;> rfl)
  · intro w hw
    have noStore : v.getMem w = b.getMem w := by cases l <;> rfl
    rw [noStore]
    unfold b writeHash
    rw [MachineState.getMem_setPC,ports.output]
    simp only [MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne]
    all_goals rintro rfl; revert hw; decide


/-- `LowerLeafRound.route`, also returning the plain case and the fold pair. -/
private theorem route2 {k : Nat} (pc : s.pc = if d < plain l then hashPC l else foldPC l)
    (digit : s.getReg .x9 = BitVec.ofNat 64 d) (step : s.getReg .x29 = BitVec.ofNat 64 k)
    (src : s.getReg .x10 = 0x2000) (ends : s.getReg .x28 = 0x6000)
    (hd : d < chains l) (hk : k < rounds l) :
    ∃ t, Steps Signer.image s (foldSteps l d k) (foldCycles l d k) t ∧ t.pc = hashPC l ∧
      RegsPreserved foldRegs s t ∧ (∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat →
        t.getMem a = s.getMem a) ∧ (d < plain l → t = s) ∧
      (¬ d < plain l → LowerFold.Pair l (d - plain l) k s t) := by
  unfold foldSteps foldCycles
  by_cases plainChain : d < plain l
  · simp only [if_pos plainChain] at pc ⊢
    exact ⟨s,.refl _,pc,.refl _ _,fun _ _ => rfl,fun _ => rfl,fun n => (n plainChain).elim⟩
  simp only [if_neg plainChain] at pc ⊢
  have a : plain l = LowerFold.plain l := by cases l <;> rfl
  have b : rounds l = LowerFold.rounds l := by cases l <;> rfl
  have c : foldPC l = LowerFold.start l := by cases l <;> rfl
  have e : hashPC l = LowerFold.finish l := by cases l <;> rfl
  unfold chains at hd
  obtain ⟨t,r,here,regs,mem,pair⟩ := LowerFold.run (l := l) (d-plain l) k (by omega)
    (by omega) (pc.trans c) (by rw [digit,← a,Nat.add_sub_of_le (by omega)]) step src ends
  exact ⟨t,r,here.trans e.symm,regs,mem,fun p => (plainChain p).elim,fun _ => pair⟩

/-- The packet words 4-7. -/
def pads : List Word := [0x2020,0x2028,0x2030,0x2038]

theorem pads_range {a : Word} (ha : a ∈ pads) : 0x2020 ≤ a.toNat ∧ a.toNat < 0x2040 := by
  simp only [pads,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> decide

theorem ep_nat {j : Nat} (hj : j < 22) (c : Word) (hc : c.toNat ≤ 40) :
    (endpointAddr j + c).toNat = 0x6000 + 24*j + c.toNat := by
  rw [BitVec.toNat_add, endpoint_nat hj, Nat.mod_eq_of_lt (by omega)]

theorem add0 (x : Word) : x + 0 = x := BitVec.add_zero x

theorem ep24 (j : Nat) : endpointAddr j + 24 = endpointAddr (j+1) := by
  unfold endpointAddr
  apply BitVec.eq_of_toNat_eq
  have e : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]
  congr 1

theorem ep_add (j : Nat) (c : Word) : endpointAddr j + (24 + c) = endpointAddr (j+1) + c := by
  rw [← BitVec.add_assoc, ep24]

/-- The fold operands, read from the state at the mark. -/
structure Folded (l : Layer) (j : Nat) (s w : MachineState) : Prop where
  mask : w.getReg .x15 = LowerFold.combined l s j
  left0 : w.getMem 0x2020 = s.getMem (endpointAddr j)
  left1 : w.getMem 0x2028 = s.getMem (endpointAddr j + 8)
  right0 : w.getMem 0x2030 = if LowerFold.padded l j then 0 else s.getMem (endpointAddr j + 24)
  right1 : w.getMem 0x2038 = if LowerFold.padded l j then 0 else s.getMem (endpointAddr j + 32)

/-- The state at the header, described from the state at the mark. -/
structure Fed (l : Layer) (d k : Nat) (s w : MachineState) : Prop where
  r13 : w.getReg .x13 = s.getReg .x13
  r14 : w.getReg .x14 = s.getReg .x14
  r29 : w.getReg .x29 = s.getReg .x29
  r30 : w.getReg .x30 = s.getReg .x30
  idx : w.getMem 0x2008 = s.getMem 0x2008
  plainCase : d < plain l → w.getReg .x15 = s.getReg .x15 ∧ ∀ a ∈ pads, w.getMem a = s.getMem a
  foldCase : ¬ d < plain l → Folded l (LowerFold.firstIndex l (d - plain l) k) s w ∧
    LowerFold.firstIndex l (d - plain l) k < d ∧
    (LowerFold.padded l (LowerFold.firstIndex l (d - plain l) k) = false →
      LowerFold.firstIndex l (d - plain l) k + 1 < d)

inductive AskedRun (h : Hash) : MachineState → MachineState → ℕ → List Query → Prop where
  | steps {s t i c} (r : Steps Signer.image s i c t) : AskedRun h s t i []
  | hash {s : MachineState} (op : fetch Signer.image s = some (.base .ECALL))
      (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) :
      AskedRun h s (writeHash s (h (hashInput s))) 1 [hashInput s]
  | trans {s t u i j xs ys} (a : AskedRun h s t i xs) (b : AskedRun h t u j ys) :
      AskedRun h s u (i+j) (xs ++ ys)

private theorem turnAsked {flag : Word} {k : Nat} {t : MachineState} (e : AtMark l s flag d k)
    (hd : d < chains l) (hk : k < rounds l) (q : Turn l h flag d k s t) :
    ∃ w, AskedRun h s t (roundSteps l flag d k) [mkQuery 1 le_rfl (LeafMark.packet w)] ∧
      Fed l d k s w ∧
      LeafMark.live t (FoldRound.result (h (mkQuery 1 le_rfl (LeafMark.packet w)))) ∧
      t.getReg .x30 = s.getReg .x30 ∧ t.getMem 0x2008 = s.getMem 0x2008 ∧
      (∀ a ∈ pads, t.getMem a = w.getMem a) ∧
      (∀ a : Word, 0x6000 ≤ a.toNat → a.toNat < 0x6210 → t.getMem a = s.getMem a) := by
  obtain ⟨u,r,pc,regs,-,effect⟩ := mark e hd hk.le
  rw [if_neg hk.ne] at pc
  obtain ⟨v,sq,vpc,vr,vm⟩ := select_run pc ((regs _ (by decide)).trans e.digit) hd
  have same : RegsPreserved [.x24,.x20] s v := regs.trans vr (by decide) (by decide)
  have far : ∀ a : Word, a.toNat < 0x800000 → v.getMem a = s.getMem a := by
    intro a ha
    rw [vm a]
    exact effect.frame a (fun _ => Or.inl (by have := buf_range l; omega))
  obtain ⟨w,b,wpc,wr,wm,wplain,wfold⟩ := route2 vpc ((same _ (by decide)).trans e.digit)
    ((same _ (by decide)).trans e.step) ((same _ (by decide)).trans e.ports.input)
    ((same _ (by decide)).trans e.ends) hd hk
  have kept : RegsPreserved (.x24 :: foldRegs) s w := same.trans wr (by decide) (by decide)
  have ports : Ports w := ⟨(kept _ (by decide)).trans e.ports.mode,
    (kept _ (by decide)).trans e.ports.input,(kept _ (by decide)).trans e.ports.len,
    (kept _ (by decide)).trans e.ports.output,(kept _ (by decide)).trans e.ports.radix⟩
  obtain ⟨u2,rh,u2pc,op,p2,valid,query,hregs,hmem⟩ := header_run' wpc ports
  obtain ⟨t',ra,-,-,live,aregs,amem⟩ := answer_run' u2pc p2 (h (hashInput u2))
  have call : Exact h u2 (writeHash u2 (h (hashInput u2))) 1 130 1 := by
    have blocks : (hashInput u2).blocks = 1 := by rw [query,mkQuery_blocks]
    exact .hash op p2.mode valid blocks
  have run := Exact.trans (Exact.trans (Exact.trans (Exact.steps ((r.trans sq).trans b))
    (Exact.steps rh)) call) (Exact.steps ra)
  have eq := det q.run (Exact.price_eq run (by unfold roundSteps; omega) rfl rfl)
  subst eq
  rw [query] at live
  have w2008 : w.getMem 0x2008 = s.getMem 0x2008 :=
    (wm _ (Or.inl (by decide))).trans (far _ (by decide))
  have asked := ((AskedRun.steps (h := h) (((r.trans sq).trans b).trans rh)).trans
    (.hash op p2.mode valid)).trans (.steps ra)
  rw [List.nil_append,List.append_nil,query] at asked
  refine ⟨w,?_,⟨kept _ (by decide),kept _ (by decide),kept _ (by decide),kept _ (by decide),
    w2008,?_,?_⟩,live,?_,?_,?_,?_⟩
  · convert asked using 1 <;> unfold roundSteps <;> omega
  · intro hp
    rw [wplain hp]
    exact ⟨same _ (by decide),fun a ha => far a (by have := pads_range ha; omega)⟩
  · intro hp
    have pair := wfold hp
    have a : plain l = LowerFold.plain l := by cases l <;> rfl
    have bb : rounds l = LowerFold.rounds l := by cases l <;> rfl
    have hd' := hd
    unfold chains at hd'
    obtain ⟨-,-,-,lt,lt1,-⟩ := LowerFold.selected (l := l) (i := d - plain l) (k := k)
      (by omega) (by omega)
    rw [← a, Nat.add_sub_of_le (by omega)] at lt lt1
    have hj : LowerFold.firstIndex l (d - plain l) k < 22 := by
      have := max_chains l; omega
    have fe (c : Word) (hc : c.toNat ≤ 40) :
        v.getMem (endpointAddr (LowerFold.firstIndex l (d - plain l) k) + c) =
        s.getMem (endpointAddr (LowerFold.firstIndex l (d - plain l) k) + c) :=
      far _ (by rw [ep_nat hj c hc]; omega)
    have f0 := fe 0 (by decide)
    rw [add0] at f0
    refine ⟨⟨?_,?_,?_,?_,?_⟩,lt,lt1⟩
    · rw [pair.mask]
      unfold LowerFold.combined LowerFold.firstHigh
      rw [same .x15 (by decide),fe 16 (by decide),fe 40 (by decide)]
    · rw [pair.left0,f0]
    · rw [pair.left1,fe 8 (by decide)]
    · rw [pair.right0,fe 24 (by decide)]
    · rw [pair.right1,fe 32 (by decide)]
  · rw [aregs _ (by decide),hregs _ (by decide)]
    exact kept _ (by decide)
  · rw [amem _ (Or.inl (by decide)),hmem _ (Or.inr (Or.inr (by decide)))]
    exact w2008
  · intro a ha
    have := pads_range ha
    rw [amem _ (Or.inl (by omega)),hmem _ (Or.inr (Or.inl (by omega)))]
  · intro a lo hi
    rw [amem _ (Or.inr (by omega)),hmem _ (Or.inr (Or.inl (by omega))),
      wm _ (Or.inr (by omega))]
    exact far _ (by omega)

theorem turn_spec {flag : Word} {k : Nat} {t : MachineState} (e : AtMark l s flag d k)
    (hd : d < chains l) (hk : k < rounds l) (q : Turn l h flag d k s t) :
    ∃ w, Fed l d k s w ∧
      LeafMark.live t (FoldRound.result (h (mkQuery 1 le_rfl (LeafMark.packet w)))) ∧
      t.getReg .x30 = s.getReg .x30 ∧ t.getMem 0x2008 = s.getMem 0x2008 ∧
      (∀ a ∈ pads, t.getMem a = w.getMem a) ∧
      (∀ a : Word, 0x6000 ≤ a.toNat → a.toNat < 0x6210 → t.getMem a = s.getMem a) := by
  obtain ⟨w,_,rest⟩ := turnAsked e hd hk q
  exact ⟨w,rest⟩

/-! ### Agreement -/

/-- Endpoints of chains below `d`. -/
def Ends (d : Nat) (s1 s2 : MachineState) : Prop :=
  ∀ e < d, ∀ c ∈ ([0,8,16] : List Word), s1.getMem (endpointAddr e + c) = s2.getMem (endpointAddr e + c)

theorem ep_small {e : Nat} (he : e < 22) {c : Word} (hc : c ∈ ([0,8,16] : List Word)) :
    (endpointAddr e + c).toNat = 0x6000 + 24*e + c.toNat ∧ c.toNat ≤ 16 := by
  have : c.toNat ≤ 16 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  exact ⟨ep_nat he c (by omega),this⟩

/-- Agreement at a mark. -/
structure MAgree (d : Nat) (s1 s2 : MachineState) : Prop where
  r13 : s1.getReg .x13 = s2.getReg .x13
  r14 : s1.getReg .x14 = s2.getReg .x14
  r15 : s1.getReg .x15 = s2.getReg .x15
  r30 : s1.getReg .x30 = s2.getReg .x30
  idx : s1.getMem 0x2008 = s2.getMem 0x2008
  pad : ∀ a ∈ pads, s1.getMem a = s2.getMem a
  ends : Ends d s1 s2

theorem query_eq {f g : ℕ → Word} (e : ∀ j < 8, f j = g j) :
    mkQuery 1 le_rfl f = mkQuery 1 le_rfl g := by
  have hs : ShrincsGolfCandidate.S2795.Wire.packWords (8*1) f =
      ShrincsGolfCandidate.S2795.Wire.packWords (8*1) g := by
    unfold ShrincsGolfCandidate.S2795.Wire.packWords
    rw [Finset.sum_congr rfl (fun i hi => by rw [e i (by simpa using hi)])]
  unfold mkQuery
  rw [hs]

theorem packet_eq {w1 w2 : MachineState} (r13 : w1.getReg .x13 = w2.getReg .x13)
    (r14 : w1.getReg .x14 = w2.getReg .x14) (r15 : w1.getReg .x15 = w2.getReg .x15)
    (r29 : w1.getReg .x29 = w2.getReg .x29) (r30 : w1.getReg .x30 = w2.getReg .x30)
    (idx : w1.getMem 0x2008 = w2.getMem 0x2008) (pad : ∀ a ∈ pads, w1.getMem a = w2.getMem a) :
    ∀ j < 8, LeafMark.packet w1 j = LeafMark.packet w2 j := by
  intro j hj
  unfold LeafMark.packet
  split_ifs with h0 h2 h3
  · rw [r15,r29,r30]
  · exact r13
  · exact r14
  · have : j = 1 ∨ 4 ≤ j := by omega
    rcases this with rfl | h4
    · rw [show (0x2000 : Word) + BitVec.ofNat 64 (8*1) = 0x2008 from by decide]
      exact idx
    · apply pad
      interval_cases j <;> decide

theorem live_eq {t1 t2 : MachineState} {x : FoldRound.Node} (a : LeafMark.live t1 x)
    (b : LeafMark.live t2 x) :
    t1.getReg .x13 = t2.getReg .x13 ∧ t1.getReg .x14 = t2.getReg .x14 ∧
      t1.getReg .x15 = t2.getReg .x15 := by
  obtain ⟨a1,a2,a3⟩ := FoldRound.Represents.parts a
  obtain ⟨b1,b2,b3⟩ := FoldRound.Represents.parts b
  exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩

/-- One round keeps the agreement. -/
theorem turn_queries {f1 f2 : Word} {k : Nat} {s1 s2 t1 t2 : MachineState}
    (e1 : AtMark l s1 f1 d k) (e2 : AtMark l s2 f2 d k) (hd : d < chains l) (hk : k < rounds l)
    (q1 : Turn l h f1 d k s1 t1) (q2 : Turn l h f2 d k s2 t2) (A : MAgree d s1 s2) :
    MAgree d t1 t2 ∧ t1.getReg .x30 = s1.getReg .x30 ∧
    ∃ w : MachineState, w.getReg .x30 = s1.getReg .x30 ∧
      AskedRun h s1 t1 (roundSteps l f1 d k) [mkQuery 1 le_rfl (LeafMark.packet w)] ∧
      AskedRun h s2 t2 (roundSteps l f2 d k) [mkQuery 1 le_rfl (LeafMark.packet w)] := by
  obtain ⟨w1,run1,F1,L1,x1,i1,p1,n1⟩ := turnAsked e1 hd hk q1
  obtain ⟨w2,run2,F2,L2,x2,i2,p2,n2⟩ := turnAsked e2 hd hk q2
  have mc := max_chains l
  -- the state at the header agrees on the packet
  have r15pad : w1.getReg .x15 = w2.getReg .x15 ∧ ∀ a ∈ pads, w1.getMem a = w2.getMem a := by
    by_cases hp : d < plain l
    · obtain ⟨a1,b1⟩ := F1.plainCase hp
      obtain ⟨a2,b2⟩ := F2.plainCase hp
      exact ⟨a1.trans (A.r15.trans a2.symm),fun a ha => (b1 a ha).trans ((A.pad a ha).trans (b2 a ha).symm)⟩
    · obtain ⟨G1,lt,lt1⟩ := F1.foldCase hp
      obtain ⟨G2,-,-⟩ := F2.foldCase hp
      have E (e : Nat) (he : e < d) (c : Word) (hc : c ∈ ([0,8,16] : List Word)) :=
        A.ends e he c hc
      have e0 := E _ lt 0 (by simp)
      rw [add0] at e0
      refine ⟨?_,?_⟩
      · rw [G1.mask,G2.mask]
        unfold LowerFold.combined LowerFold.firstHigh
        rw [A.r15,E _ lt 16 (by simp)]
        cases hp' : LowerFold.padded l (LowerFold.firstIndex l (d - plain l) k)
        · have n1 := E _ (lt1 hp') 16 (by simp)
          rw [← ep_add] at n1
          simp only [Bool.false_eq_true, if_false]
          rw [show (40 : Word) = 24 + 16 from rfl, n1]
        · rfl
      · intro a ha
        simp only [pads,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · rw [G1.left0,G2.left0,e0]
        · rw [G1.left1,G2.left1,E _ lt 8 (by simp)]
        · rw [G1.right0,G2.right0]
          cases hp' : LowerFold.padded l (LowerFold.firstIndex l (d - plain l) k)
          · have n0 := E _ (lt1 hp') 0 (by simp)
            rw [add0,← ep24] at n0
            simp only [Bool.false_eq_true, if_false]
            exact n0
          · rfl
        · rw [G1.right1,G2.right1]
          cases hp' : LowerFold.padded l (LowerFold.firstIndex l (d - plain l) k)
          · have n8 := E _ (lt1 hp') 8 (by simp)
            rw [← ep_add] at n8
            simp only [Bool.false_eq_true, if_false]
            rw [show (32 : Word) = 24 + 8 from rfl, n8]
          · rfl
  have pk := packet_eq (F1.r13.trans (A.r13.trans F2.r13.symm))
    (F1.r14.trans (A.r14.trans F2.r14.symm)) r15pad.1
    (F1.r29.trans ((e1.step.trans e2.step.symm).trans F2.r29.symm))
    (F1.r30.trans (A.r30.trans F2.r30.symm)) (F1.idx.trans (A.idx.trans F2.idx.symm)) r15pad.2
  rw [← query_eq pk] at run2
  refine ⟨?_,x1,w1,F1.r30,run1,run2⟩
  rw [query_eq pk] at L1
  obtain ⟨g13,g14,g15⟩ := live_eq L1 L2
  refine ⟨g13,g14,g15,x1.trans (A.r30.trans x2.symm),i1.trans (A.idx.trans i2.symm),
    fun a ha => (p1 a ha).trans ((r15pad.2 a ha).trans (p2 a ha).symm),?_⟩
  intro e he c hc
  obtain ⟨en,cs⟩ := ep_small (show e < 22 by omega) hc
  rw [n1 _ (by omega) (by omega),n2 _ (by omega) (by omega)]
  exact A.ends e he c hc

theorem turn_agree {f1 f2 : Word} {k : Nat} {s1 s2 t1 t2 : MachineState}
    (e1 : AtMark l s1 f1 d k) (e2 : AtMark l s2 f2 d k) (hd : d < chains l) (hk : k < rounds l)
    (q1 : Turn l h f1 d k s1 t1) (q2 : Turn l h f2 d k s2 t2) (A : MAgree d s1 s2) :
    MAgree d t1 t2 := by
  exact (turn_queries e1 e2 hd hk q1 q2 A).1

theorem ViaMarks.stop' {flag : Word} {k : Nat} {s t : MachineState}
    (q : ViaMarks l h flag d k s t) (hk : k = rounds l) : t = s := by
  induction q with
  | endAt => rfl
  | next _ bound _ _ _ => omega

theorem ViaMarks.head {flag : Word} {k : Nat} {s u : MachineState}
    (q : ViaMarks l h flag d k s u) (hk : k < rounds l) :
    AtMark l s flag d k ∧ ∃ t, Turn l h flag d k s t ∧ ViaMarks l h flag d (k+1) t u := by
  cases q with
  | endAt e => omega
  | next e _ r rest => exact ⟨e,_,r,rest⟩

/-- All rounds of one chain keep the agreement. -/
theorem marks_agree {f1 f2 : Word} {k : Nat} {s1 u1 : MachineState}
    (q1 : ViaMarks l h f1 d k s1 u1) (hd : d < chains l) :
    ∀ {s2 u2 : MachineState}, ViaMarks l h f2 d k s2 u2 → MAgree d s1 s2 → MAgree d u1 u2 := by
  induction q1 with
  | endAt e1 =>
    intro s2 u2 q2 A
    rw [q2.stop' rfl]
    exact A
  | @next k s1 t1 u1 e1 bound r1 rest1 ih =>
    intro s2 u2 q2 A
    obtain ⟨e2,t2,r2,rest2⟩ := q2.head bound
    exact ih rest2 (turn_agree e1 e2 hd bound r1 r2 A)

/-- Agreement at a chain start. -/
structure CAgree (n d : Nat) (s1 s2 : MachineState) : Prop where
  words : ∀ i < n, LeafPoly.words s1 i = LeafPoly.words s2 i
  r4 : s1.getReg .x4 = s2.getReg .x4
  r27 : s1.getReg .x27 = s2.getReg .x27
  idx : s1.getMem 0x2008 = s2.getMem 0x2008
  ends : Ends d s1 s2

theorem horner_congr {cs ds : ℕ → LeafPoly.Triple} (x d : Word) :
    ∀ n, (∀ i < n, cs i = ds i) → ∀ a, LeafPoly.horner cs x d n a = LeafPoly.horner ds x d n a
  | 0, _, a => rfl
  | n+1, e, a => by
    unfold LeafPoly.horner
    rw [e n (by omega)]
    exact horner_congr x d n (fun i hi => e i (by omega)) _

/-- One chain's memory frame (as in `Via.frame`). -/
theorem Chain.frame' {flag : Word} {n : Nat} {s t : MachineState} (c : Chain l h flag n d s t)
    (hd : d < chains l) (p : Word) (hp : unaffected l flag (slot l d 0) p) (far : awayEnd d p) :
    t.getMem p = s.getMem p := by
  obtain ⟨v,-,-,a,-,b⟩ := c.setup
  have safe : LeafPoly.OutsidePacket p := by
    have tmp := hp.1
    unfold awayPacket at tmp
    unfold LeafPoly.OutsidePacket
    omega
  exact (b.frame hd p hp far).trans (a.frame p safe)

/-- A chain keeps the agreement and adds its endpoint. -/
theorem chain_agree {f1 f2 : Word} {n : Nat} {s1 s2 t1 t2 : MachineState}
    (a1 : AtChain l s1 f1 n d) (a2 : AtChain l s2 f2 n d) (c1 : Chain l h f1 n d s1 t1)
    (c2 : Chain l h f2 n d s2 t2) (hd : d < chains l) (hn : n ≤ 25) (A : CAgree n d s1 s2) :
    CAgree n (d+1) t1 t2 := by
  have mc := max_chains l
  have buf := buf_range l
  obtain ⟨u1,-,m1,p1,acc1,b1⟩ := c1.setup
  obtain ⟨u2,-,m2,p2,acc2,b2⟩ := c2.setup
  have hacc : LeafPoly.acc u1 = LeafPoly.acc u2 := by
    rw [acc1,acc2,horner_congr _ _ n A.words]
    unfold LeafPoly.evalPoint
    rw [A.r27,a1.digit,a2.digit]
  have M : MAgree d u1 u2 := by
    refine ⟨congrArg Prod.fst hacc,congrArg (fun x => x.2.1) hacc,congrArg (fun x => x.2.2) hacc,
      ?_,?_,?_,?_⟩
    · rw [p1.hdr,p2.hdr]
      unfold word
      rw [A.r4,a1.digit,a2.digit]
    · rw [p1.frame _ (Or.inl (by decide)),p2.frame _ (Or.inl (by decide))]
      exact A.idx
    · intro a ha
      rw [p1.pad a ha,p2.pad a ha]
    · intro e he c hc
      obtain ⟨en,cs⟩ := ep_small (show e < 22 by omega) hc
      rw [p1.frame _ (Or.inr (by omega)),p2.frame _ (Or.inr (by omega))]
      exact A.ends e he c hc
  obtain ⟨v1,w1,via1,-,sv1,rg1,out1⟩ := b1.path
  obtain ⟨v2,w2,via2,-,sv2,rg2,out2⟩ := b2.path
  have M' := marks_agree via1 hd via2 M
  have unaff (f : Word) (p : Word) (lo : 0x2060 ≤ p.toNat) (hi : p.toNat < 0x800000) :
      unaffected l f (slot l d 0) p :=
    ⟨by unfold awayPacket; omega,fun _ => Or.inl (by omega)⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    have ci := LeafPoly.coeff_nat (i := i) (by omega)
    have g (f : Word) (n' : Nat) (t s : MachineState) (c : Chain l h f n' d s t) (o : Word)
        (ho : o.toNat ≤ 16) : t.getMem (LeafPoly.coeff i + o) = s.getMem (LeafPoly.coeff i + o) := by
      have ad : (LeafPoly.coeff i + o).toNat = 0x5000 + 24*i + o.toNat := by
        rw [BitVec.toNat_add,ci,Nat.mod_eq_of_lt (by omega)]
      exact c.frame' hd _ (unaff f _ (by omega) (by omega)) (by unfold awayEnd; omega)
    have z1 := g f1 n t1 s1 c1 0 (by decide)
    have z2 := g f2 n t2 s2 c2 0 (by decide)
    rw [add0] at z1 z2
    unfold LeafPoly.words
    rw [z1,z2,g f1 n t1 s1 c1 8 (by decide),g f2 n t2 s2 c2 8 (by decide),
      g f1 n t1 s1 c1 16 (by decide),g f2 n t2 s2 c2 16 (by decide)]
    exact A.words i hi
  · rw [c1.regs _ (by decide),c2.regs _ (by decide)]
    exact A.r4
  · rw [c1.regs _ (by decide),c2.regs _ (by decide)]
    exact A.r27
  · have i08 : (0x2008 : Word).toNat = 8200 := rfl
    have U (f : Word) : unaffected l f (slot l d 0) 0x2008 :=
      ⟨Or.inr (Or.inr i08),fun _ => Or.inl (by rw [i08]; omega)⟩
    have W : awayEnd d 0x2008 := by unfold awayEnd; rw [i08]; omega
    rw [c1.frame' hd _ (U f1) W,c2.frame' hd _ (U f2) W]
    exact A.idx
  · intro e he c hc
    obtain ⟨en,cs⟩ := ep_small (show e < 22 by omega) hc
    have endp (v w t : MachineState) (out : Endpoint l w t d) (sv : ∀ a : Word, a.toNat < 0x800000 →
        w.getMem a = v.getMem a) (ne : e < d) : t.getMem (endpointAddr e + c) = v.getMem (endpointAddr e + c) := by
      have dn := ep_nat (j := d) (by omega)
      rw [out.frame _ (ne_of_apply_ne BitVec.toNat (by rw [en,endpoint_nat (by omega)]; omega))
        (ne_of_apply_ne BitVec.toNat (by rw [en,dn 8 (by decide)]; simp; omega))
        (ne_of_apply_ne BitVec.toNat (by rw [en,dn 16 (by decide)]; simp; omega))]
      exact sv _ (by omega)
    by_cases here : e = d
    · subst here
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl
      · rw [add0,out1.lo,out2.lo,rg1 _ (by decide),rg2 _ (by decide)]
        exact M'.r13
      · rw [out1.mid,out2.mid,rg1 _ (by decide),rg2 _ (by decide)]
        exact M'.r14
      · rw [out1.hi,out2.hi,rg1 _ (by decide),rg2 _ (by decide)]
        exact M'.r15
    · have sv (f : Word) (v w : MachineState) (q : Saved l f v w (slot l d (rounds l))) :
          ∀ a : Word, a.toNat < 0x800000 → w.getMem a = v.getMem a :=
        fun a ha => q.frame a (fun _ => Or.inl (by omega))
      rw [endp v1 w1 t1 out1 (sv f1 v1 w1 sv1) (by omega),endp v2 w2 t2 out2 (sv f2 v2 w2 sv2) (by omega)]
      exact M'.ends e (by omega) c hc

theorem Via.stop' {flag : Word} {n : Nat} {s t : MachineState}
    (q : Via l h flag n d s t) (hd : d = chains l) : t = s := by
  induction q with
  | endAt => rfl
  | next hd' _ _ _ => omega

theorem Via.head {flag : Word} {n : Nat} {s t : MachineState}
    (q : Via l h flag n d s t) (hd : d < chains l) :
    ∃ u, Chain l h flag n d s u ∧ Via l h flag n (d+1) u t := by
  cases q with
  | endAt => omega
  | next _ c rest => exact ⟨_,c,rest⟩

/-- **Chain-level agreement**: two runs through all chains of a leaf. -/
theorem via_agree {f1 f2 : Word} {n : Nat} {s1 t1 : MachineState}
    (p1 : Via l h f1 n d s1 t1) (hn : n ≤ 25) :
    ∀ {s2 t2 : MachineState}, Via l h f2 n d s2 t2 → AtChain l s1 f1 n d → AtChain l s2 f2 n d →
      CAgree n d s1 s2 → CAgree n (chains l) t1 t2 := by
  induction p1 with
  | endAt s1 =>
    intro s2 t2 p2 _ _ A
    rw [p2.stop' rfl]
    exact A
  | @next d s1 u1 t1 hd c1 rest1 ih =>
    intro s2 t2 p2 a1 a2 A
    obtain ⟨u2,c2,rest2⟩ := p2.head hd
    exact ih rest2 c1.next c2.next (chain_agree a1 a2 c1 c2 hd hn A)

#print axioms turn_spec
#print axioms turn_queries
#print axioms turn_agree
#print axioms chain_agree
#print axioms via_agree
end Alias29.U2752.LowerLeaf
