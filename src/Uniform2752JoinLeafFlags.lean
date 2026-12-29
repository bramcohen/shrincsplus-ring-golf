import Uniform2752JoinLeafDet

/-! The join's named input `LeafFlags`: in a leaf run, the words at offsets 16, 40 and
64 of every leaf frame's triple are 0 or 1.

Each triple is a copy of the last three endpoints (`Exported`), so these offsets hold the
high words of endpoints `plain l + 6`, `+7` and `+8`.  An endpoint's high word is x15
at the endpoint write (`Endpoint.hi`).  The mark before it keeps x15, and at the last
mark x15 is what the last round's hash left: the answer's third word reduced mod 131 and
shifted right by 7 (`hash_run`'s `live`, whose `Represents.bound` is `hi < 2`).

`Turn` and `Body` do not record that bound, so `turn_bit` reruns a round and uses
`det`: two exact traces of the same length from the same state end in the same state.
The bound then passes through the later chains (`Via.frame`), the copy (`Exported`),
the later leaves of the group (`Batch.frame`) and the later groups (`Stored`). -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (Runs Ports endpointAddr endpoint_nat triples)
open All
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1250000

variable {l : Layer} {h : Hash} {s t u : MachineState} {flag : Word} {d k n : Nat}
  {seed : BitVec 128} {tree : Word} {g i : Nat}

/-- Exact traces are deterministic in their length. -/
theorem det {t' : MachineState} {k c b c' b' : Nat} (r : Exact h s t k c b)
    (r' : Exact h s t' k c' b') : t = t' := by
  have a := r.runs 0
  have a' := r'.runs 0
  rw [Nat.zero_add] at a a'
  have e := congrArg Execution.state (a.symm.trans a')
  simpa [Riscv.execute, Execution.charge, evalWithAnswerFn_pure] using e

/-- `LowerLeafRound.route`, which is private there. -/
private theorem route' (pc : s.pc = if d < plain l then hashPC l else foldPC l)
    (digit : s.getReg .x9 = BitVec.ofNat 64 d) (step : s.getReg .x29 = BitVec.ofNat 64 k)
    (src : s.getReg .x10 = 0x2000) (ends : s.getReg .x28 = 0x6000)
    (hd : d < chains l) (hk : k < rounds l) :
    ∃ t, Steps Signer.image s (foldSteps l d k) (foldCycles l d k) t ∧ t.pc = hashPC l ∧
      RegsPreserved foldRegs s t ∧ ∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat →
        t.getMem a = s.getMem a := by
  unfold foldSteps foldCycles
  by_cases plainChain : d < plain l
  · simp only [if_pos plainChain] at pc ⊢
    exact ⟨s,.refl _,pc,.refl _ _,fun _ _ => rfl⟩
  simp only [if_neg plainChain] at pc ⊢
  have a : plain l = LowerFold.plain l := by cases l <;> rfl
  have b : rounds l = LowerFold.rounds l := by cases l <;> rfl
  have c : foldPC l = LowerFold.start l := by cases l <;> rfl
  have e : hashPC l = LowerFold.finish l := by cases l <;> rfl
  unfold chains at hd
  obtain ⟨t,r,here,regs,mem,-⟩ := LowerFold.run (l := l) (d-plain l) k (by omega)
    (by omega) (pc.trans c) (by rw [digit,← a,Nat.add_sub_of_le (by omega)]) step src ends
  exact ⟨t,r,here.trans e.symm,regs,mem⟩

/-- After a round, x15 is a bit. -/
theorem turn_bit (e : AtMark l s flag d k) (hd : d < chains l) (hk : k < rounds l)
    (q : Turn l h flag d k s t) : (t.getReg .x15).toNat < 2 := by
  obtain ⟨u,r,pc,regs,-,-⟩ := mark e hd hk.le
  rw [if_neg hk.ne] at pc
  obtain ⟨v,sq,vpc,vr,-⟩ := select_run pc ((regs _ (by decide)).trans e.digit) hd
  have same : RegsPreserved [.x24,.x20] s v := regs.trans vr (by decide) (by decide)
  obtain ⟨w,b,wpc,wr,-⟩ := route' vpc ((same _ (by decide)).trans e.digit)
    ((same _ (by decide)).trans e.step) ((same _ (by decide)).trans e.ports.input)
    ((same _ (by decide)).trans e.ends) hd hk
  have kept : RegsPreserved (.x24 :: foldRegs) s w := same.trans wr (by decide) (by decide)
  have ports : Ports w := ⟨(kept _ (by decide)).trans e.ports.mode,
    (kept _ (by decide)).trans e.ports.input,(kept _ (by decide)).trans e.ports.len,
    (kept _ (by decide)).trans e.ports.output,(kept _ (by decide)).trans e.ports.radix⟩
  obtain ⟨t',y,-,-,live,-,-⟩ := hash_run h wpc ports
  have run := Exact.trans (Exact.steps ((r.trans sq).trans b)) y
  have eq := det q.run (Exact.price_eq run (by unfold roundSteps; omega) rfl rfl)
  rw [eq]
  exact live.bound

theorem ViaMarks.stop (q : ViaMarks l h flag d k s t) (hk : k = rounds l) : t = s := by
  induction q with
  | endAt => rfl
  | next _ bound _ _ _ => omega

theorem ViaMarks.bit (q : ViaMarks l h flag d k s t) (hd : d < chains l) (hk : k < rounds l) :
    (t.getReg .x15).toNat < 2 := by
  induction q with
  | endAt => omega
  | @next k s t u e bound r rest ih =>
    by_cases more : k+1 < rounds l
    · exact ih more
    · rw [rest.stop (by omega)]
      exact turn_bit e hd bound r

theorem rounds_pos (l : Layer) : 0 < rounds l := by cases l <;> decide

theorem hi_nat (hd : d < chains l) : (endpointAddr d + 16).toNat = 0x6000 + 24*d + 16 := by
  have small := lt_of_lt_of_le hd (max_chains l)
  have e : (16 : Word).toNat = 16 := rfl
  rw [BitVec.toNat_add, endpoint_nat small, e, Nat.mod_eq_of_lt (by omega)]

/-- The high word of a chain's endpoint is a bit. -/
theorem Body.bit (q : Body l h flag d s t) (hd : d < chains l) :
    (t.getMem (endpointAddr d + 16)).toNat < 2 := by
  obtain ⟨u,v,via,-,-,regs,out⟩ := q.path
  rw [out.hi, regs _ (by decide)]
  exact via.bit hd (rounds_pos l)

theorem Chain.bit (c : Chain l h flag n d s t) (hd : d < chains l) :
    (t.getMem (endpointAddr d + 16)).toNat < 2 := by
  obtain ⟨u,-,-,-,-,b⟩ := c.setup
  exact b.bit hd

/-- After all chains, every endpoint's high word is a bit. -/
theorem Via.bit (path : Via l h flag n d s t) (e : Nat) (lo : d ≤ e) (hi : e < chains l) :
    (t.getMem (endpointAddr e + 16)).toNat < 2 := by
  induction path with
  | endAt => omega
  | @next d s u t hd c rest ih =>
    by_cases here : e = d
    · subst here
      have buf := buf_range l
      have mc := max_chains l
      rw [rest.frame _ ⟨by unfold awayPacket; rw [hi_nat hd]; omega,
        fun _ => by rw [hi_nat hd]; omega⟩ (by unfold awayEnd; rw [hi_nat hd]; omega)]
      exact c.bit hd
    · exact ih (by omega)

theorem source_eq (j : Nat) (hj : j ∈ [2,5,8]) :
    source l j = endpointAddr (plain l + 6 + j/3) + 16 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl|rfl|rfl <;> cases l <;> decide

/-- A leaf's triple has bits at offsets 16, 40 and 64. -/
theorem ResultLeaf.bits (q : ResultLeaf l h s t seed tree g i) (j : Nat) (hj : j ∈ [2,5,8]) :
    (t.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j))).toNat < 2 := by
  obtain ⟨u,v,-,-,-,via,disp⟩ := q.trace
  have j9 : j < 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have j8 : j/3 ≤ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  rw [disp.output.words j j9, source_eq j hj]
  exact via.bit _ (Nat.zero_le _) (by unfold chains; omega)

theorem small_f (hi : i < size l g) : 12*g+i < 992 := by
  cases l <;> simp only [size,count] at hi <;> omega

theorem Batch.bits (q : Batch l h seed tree g i s t) (i' : Nat) (lo : i ≤ i')
    (hi : i' < size l g) (j : Nat) (hj : j ∈ [2,5,8]) :
    (t.getMem (triples (12*g+i') + BitVec.ofNat 64 (8*j))).toNat < 2 := by
  have j9 : j < 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  induction q with
  | @last i s t endAt r =>
    have : i' = i := by omega
    subst this
    exact r.bits j hj
  | @next i s u t more r rest ih =>
    by_cases here : i' = i
    · subst here
      have a := triple_addr (small_f hi) j9
      have buf := buf_range l
      have f := small_f hi
      rw [rest.frame _ (by unfold awayPacket; rw [a]; omega) (by unfold awayEnd; rw [a]; omega)
        (by rw [a]; omega) (fun _ _ => by rw [a]; omega)]
      exact r.bits j hj
    · exact ih (by omega)

theorem All.Cut.bits (c : Cut l h tree s t g) (i : Nat) (hi : i < size l g) (j : Nat)
    (hj : j ∈ [2,5,8]) :
    (t.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j))).toNat < 2 := by
  have j9 : j < 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  obtain ⟨a,b,-,grp,-,-,-,-,st⟩ := c
  obtain ⟨u,-,-,bat⟩ := grp.trace
  have e : t.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j)) =
      b.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j)) := st.word hi j9
  rw [e]
  exact bat.bits i (Nat.zero_le _) hi j hj

#print axioms det
#print axioms turn_bit
#print axioms All.Cut.bits
end Alias29.U2752.LowerLeaf

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinHeap
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
set_option autoImplicit false

theorem leaf_small {l : Layer} {j : Nat} (lo : LowerFrames.count l/2 ≤ j)
    (hi : j < LowerFrames.count l) : leaf (layer l) j < LowerLeaf.count l := by
  have c := JoinSweep.layer_count l
  have sz := sizes (layer l)
  have le : Uniform2752.JoinHeap.leaves (layer l) ≤ LowerLeaf.count l := by cases l <;> decide
  unfold leaf
  split <;> omega

/-- **LeafFlags.** -/
theorem leafFlags (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) :
    LeafFlags seed q p l := by
  intro s u _ out j lo hi a ha
  obtain ⟨a0,k,c,-,-,-,built⟩ := out
  have hf := leaf_small lo hi
  obtain ⟨f, hfe⟩ : ∃ f, f = leaf (layer l) j := ⟨_, rfl⟩
  rw [← hfe] at hf
  have hg : f/12 < LowerLeaf.groups l := by
    cases l <;> simp only [LowerLeaf.count, LowerLeaf.groups] at hf ⊢ <;> omega
  have hs : f%12 < LowerLeaf.size l (f/12) := by
    cases l <;> simp only [LowerLeaf.count, LowerLeaf.size] at hf ⊢ <;> omega
  have cut := built.cuts (f/12) hg
  have base : JoinSweep.tripleBase l j = LeafMark.triples (12*(f/12) + f%12) := by
    rw [JoinSweep.tripleBase, ← hfe, LeafMark.triples, Nat.div_add_mod]
  have bit (o : Nat) (ho : o ∈ [2,5,8]) :
      (u.getMem (JoinSweep.tripleBase l j + BitVec.ofNat 64 (8*o))).toNat ≤ 1 := by
    rw [base]
    have := LowerLeaf.All.Cut.bits cut (f%12) hs o ho
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact bit 2 (by simp)
  · exact bit 5 (by simp)
  · exact bit 8 (by simp)

#print axioms leafFlags
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
