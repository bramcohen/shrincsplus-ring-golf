import Uniform2752JoinLeafDetChain

/-! LeafDet, part two: from one leaf to the whole leaf run, and the named input `LeafDet`.

* `leaf_entry`: the five entry instructions of a leaf keep x4 and x27.  Their first one loads
  through the stack pointer, which the trace does not record; the load succeeded, so its access
  is valid, the symbolic block runs, and `det` pins the trace's state to it.
* `result_agree`: two leaf runs of the same leaf, seed, tree word and hash write the same nine
  words to its triple (the coefficient table is `AtLeaf.values`, a function of the replies).
* `batch_agree`, `cut_agree`: the same through the rest of the group (`Batch.frame`) and the
  later groups (`Stored`).
* `leafDet`: the named input.  With `LeafFlags`, `leafFunction` now holds outright. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (Ports endpointAddr endpoint_nat triples)
open All
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

variable {l : Layer} {h : Hash} {s u : MachineState} {seed : BitVec 128} {tree : Word}
  {g i : Nat}

set_option maxRecDepth 200000 in
/-- The leaf entry keeps every register but x6, x9, x24 and x28. -/
theorem leaf_entry {c0 : Nat} (pc : s.pc = leafPC l) (st : Steps Signer.image s 5 c0 u) :
    RegsPreserved leafRegs s u := by
  have st0 := st
  cases st with
  | @step _ t1 _ ins k c hf hs tail =>
    have f0 := CodeAt.fetch_at (leaf_at l) 0 _ rfl s (by rw [pc]; simp)
    rw [f0] at hf
    cases l with
    | ht0 =>
      have dec : some ins = some (.base (.LD .x6 .x2 (-2024))) := hf.symm.trans rfl
      obtain rfl := Option.some.inj dec
      have valid : memoryArgumentsValid s (.LD .x6 .x2 (-2024)) = true := by
        cases hv : memoryArgumentsValid s (.LD .x6 .x2 (-2024))
        · simp only [ordinaryStep,hv,Bool.false_eq_true,if_false,reduceCtorEq] at hs
        · rfl
      have ok : leaf0.res.obligs s := by
        simp only [Result.obligs,leaf0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        simp only [memoryArgumentsValid,memAccess] at valid
        convert valid using 3
        decide
      have run := symRun_sound leaf0 (leaf_at .ht0) s pc ok
      have e := det (h := fun _ => 0) (Exact.steps st0) (Exact.steps run)
      rw [e]
      exact SymState.regsPreserved (st := leaf0.res.st) rfl s _
    | ht1 =>
      have dec : some ins = some (.base (.LD .x6 .x2 (-2016))) := hf.symm.trans rfl
      obtain rfl := Option.some.inj dec
      have valid : memoryArgumentsValid s (.LD .x6 .x2 (-2016)) = true := by
        cases hv : memoryArgumentsValid s (.LD .x6 .x2 (-2016))
        · simp only [ordinaryStep,hv,Bool.false_eq_true,if_false,reduceCtorEq] at hs
        · rfl
      have ok : leaf1.res.obligs s := by
        simp only [Result.obligs,leaf1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        simp only [memoryArgumentsValid,memAccess] at valid
        convert valid using 3
        decide
      have run := symRun_sound leaf1 (leaf_at .ht1) s pc ok
      have e := det (h := fun _ => 0) (Exact.steps st0) (Exact.steps run)
      rw [e]
      exact SymState.regsPreserved (st := leaf1.res.st) rfl s _
    | ht2 =>
      have dec : some ins = some (.base (.LD .x6 .x2 (-2008))) := hf.symm.trans rfl
      obtain rfl := Option.some.inj dec
      have valid : memoryArgumentsValid s (.LD .x6 .x2 (-2008)) = true := by
        cases hv : memoryArgumentsValid s (.LD .x6 .x2 (-2008))
        · simp only [ordinaryStep,hv,Bool.false_eq_true,if_false,reduceCtorEq] at hs
        · rfl
      have ok : leaf2.res.obligs s := by
        simp only [Result.obligs,leaf2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
        simp only [memoryArgumentsValid,memAccess] at valid
        convert valid using 3
        decide
      have run := symRun_sound leaf2 (leaf_at .ht2) s pc ok
      have e := det (h := fun _ => 0) (Exact.steps st0) (Exact.steps run)
      rw [e]
      exact SymState.regsPreserved (st := leaf2.res.st) rfl s _

theorem source_off (o : Nat) (ho : o < 9) :
    ∃ c ∈ ([0,8,16] : List Word), source l o = endpointAddr (plain l + 6 + o/3) + c := by
  refine ⟨BitVec.ofNat 64 (8*(o%3)),?_,?_⟩
  · interval_cases o <;> decide
  · interval_cases o <;> cases l <;> decide

/-- Two runs of one leaf write the same triple. -/
theorem result_agree {s1 s2 t1 t2 : MachineState} (q1 : ResultLeaf l h s1 t1 seed tree g i)
    (q2 : ResultLeaf l h s2 t2 seed tree g i) (o : Nat) (ho : o < 9) :
    t1.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) =
      t2.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) := by
  obtain ⟨u1,v1,st1,mem1,ac1,via1,disp1⟩ := q1.trace
  obtain ⟨u2,v2,st2,mem2,ac2,via2,disp2⟩ := q2.trace
  have e1 := q1.enter
  have e2 := q2.enter
  have rg1 := leaf_entry e1.pc st1
  have rg2 := leaf_entry e2.pc st2
  have hn : digits l g ≤ 25 := by
    have : size l g ≤ 12 := by unfold size; omega
    unfold digits; omega
  have wd (s u : MachineState) (m : u.mem = s.mem) : LeafPoly.words u = LeafPoly.words s := by
    unfold LeafPoly.words MachineState.getMem
    rw [m]
  have A : CAgree (digits l g) 0 u1 u2 := by
    refine ⟨?_,?_,?_,?_,fun e he => absurd he (Nat.not_lt_zero _)⟩
    · intro k hk
      rw [wd s1 u1 mem1,wd s2 u2 mem2,e1.values k hk,e2.values k hk]
    · rw [rg1 _ (by decide),rg2 _ (by decide),e1.leaf,e2.leaf]
    · rw [rg1 _ (by decide),rg2 _ (by decide),e1.offset,e2.offset]
    · have m1 : u1.getMem 0x2008 = s1.getMem 0x2008 := by unfold MachineState.getMem; rw [mem1]
      have m2 : u2.getMem 0x2008 = s2.getMem 0x2008 := by unfold MachineState.getMem; rw [mem2]
      rw [m1,m2,e1.index,e2.index]
  have C := via_agree via1 hn via2 ac1 ac2 A
  rw [disp1.output.words o ho,disp2.output.words o ho]
  obtain ⟨c,hc,eq⟩ := source_off (l := l) o ho
  rw [eq]
  exact C.ends _ (by unfold chains; omega) c hc

theorem Batch.split {s t : MachineState} (q : Batch l h seed tree g i s t) :
    (i+1 = size l g ∧ ResultLeaf l h s t seed tree g i) ∨
      (i+1 < size l g ∧ ∃ u, ResultLeaf l h s u seed tree g i ∧ Batch l h seed tree g (i+1) u t) := by
  cases q with
  | last e r => exact .inl ⟨e,r⟩
  | next m r rest => exact .inr ⟨m,_,r,rest⟩

theorem batch_agree {s1 t1 : MachineState} (q1 : Batch l h seed tree g i s1 t1) :
    ∀ {s2 t2 : MachineState}, Batch l h seed tree g i s2 t2 → ∀ i', i ≤ i' → i' < size l g →
      ∀ o < 9, t1.getMem (triples (12*g+i') + BitVec.ofNat 64 (8*o)) =
        t2.getMem (triples (12*g+i') + BitVec.ofNat 64 (8*o)) := by
  induction q1 with
  | @last i s1 t1 endAt r1 =>
    intro s2 t2 q2 i' lo hi o ho
    rcases q2.split with ⟨-,r2⟩ | ⟨m,-⟩
    · have : i' = i := by omega
      subst this
      exact result_agree r1 r2 o ho
    · omega
  | @next i s1 u1 t1 more r1 rest1 ih =>
    intro s2 t2 q2 i' lo hi o ho
    rcases q2.split with ⟨e,-⟩ | ⟨-,u2,r2,rest2⟩
    · omega
    by_cases here : i' = i
    · subst here
      have a := triple_addr (small_f hi) ho
      have buf := buf_range l
      have f := small_f hi
      have fr (s t : MachineState) (rest : Batch l h seed tree g (i'+1) s t) :
          t.getMem (triples (12*g+i') + BitVec.ofNat 64 (8*o)) =
            s.getMem (triples (12*g+i') + BitVec.ofNat 64 (8*o)) :=
        rest.frame _ (by unfold awayPacket; rw [a]; omega) (by unfold awayEnd; rw [a]; omega)
          (by rw [a]; omega) (fun _ _ => by rw [a]; omega)
      rw [fr _ _ rest1,fr _ _ rest2]
      exact result_agree r1 r2 o ho
    · exact ih rest2 i' (by omega) hi o ho

theorem cut_agree {s1 s2 t1 t2 : MachineState} (c1 : CutJ l h tree s1 t1 g)
    (c2 : CutJ l h tree s2 t2 g)
    (key : s1.getMem 24 ++ s1.getMem 16 = s2.getMem 24 ++ s2.getMem 16)
    (i : Nat) (hi : i < size l g) (o : Nat) (ho : o < 9) :
    t1.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) =
      t2.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) := by
  obtain ⟨a1,b1,-,grp1,-,-,-,fx1,st1⟩ := c1
  obtain ⟨a2,b2,-,grp2,-,-,-,fx2,st2⟩ := c2
  obtain ⟨u1,-,-,bat1⟩ := grp1.trace
  obtain ⟨u2,-,-,bat2⟩ := grp2.trace
  have P24 : Protected 24 := Or.inl (by decide)
  have P16 : Protected 16 := Or.inl (by decide)
  have sd : a1.getMem 24 ++ a1.getMem 16 = a2.getMem 24 ++ a2.getMem 16 := by
    rw [fx1 _ P24,fx1 _ P16,fx2 _ P24,fx2 _ P16]
    exact key
  rw [sd] at bat1
  have w1 : t1.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) =
      b1.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) := st1.word hi ho
  have w2 : t2.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) =
      b2.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) := st2.word hi ho
  rw [w1,w2]
  exact batch_agree bat1 bat2 i (Nat.zero_le _) hi o ho

#print axioms leaf_entry
#print axioms result_agree
#print axioms cut_agree
end Alias29.U2752.LowerLeaf

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinHeap
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
set_option autoImplicit false

/-- **LeafDet.** -/
theorem leafDet (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : LeafDet seed q p l := by
  intro s1 u1 s2 u2 E1 L1 E2 L2 j lo hi a ha
  obtain ⟨a1,k1,c1,lf1,-,-,b1⟩ := L1
  obtain ⟨a2,k2,c2,lf2,-,-,b2⟩ := L2
  have tr1 : a1.getReg .x11 = treeWord p l := (lf1.kept _ (by decide)).trans E1.tree
  have tr2 : a2.getReg .x11 = treeWord p l := (lf2.kept _ (by decide)).trans E2.tree
  have key : a1.getMem 24 ++ a1.getMem 16 = a2.getMem 24 ++ a2.getMem 16 := by
    rw [lf1.mem _ (by decide) (by decide),lf1.mem _ (by decide) (by decide),
      lf2.mem _ (by decide) (by decide),lf2.mem _ (by decide) (by decide),E1.key,E2.key]
  have hf := leaf_small lo hi
  obtain ⟨f, hfe⟩ : ∃ f, f = leaf (layer l) j := ⟨_, rfl⟩
  rw [← hfe] at hf
  have hg : f/12 < LowerLeaf.groups l := by
    cases l <;> simp only [LowerLeaf.count, LowerLeaf.groups] at hf ⊢ <;> omega
  have hs : f%12 < LowerLeaf.size l (f/12) := by
    cases l <;> simp only [LowerLeaf.count, LowerLeaf.size] at hf ⊢ <;> omega
  have cut1 := b1.cuts (f/12) hg
  have cut2 := b2.cuts (f/12) hg
  rw [tr1] at cut1
  rw [tr2] at cut2
  have base : JoinSweep.tripleBase l j = LeafMark.triples (12*(f/12) + f%12) := by
    rw [JoinSweep.tripleBase, ← hfe, LeafMark.triples, Nat.div_add_mod]
  have word (o : Nat) (ho : o < 9) :
      u1.getMem (JoinSweep.tripleBase l j + BitVec.ofNat 64 (8*o)) =
        u2.getMem (JoinSweep.tripleBase l j + BitVec.ofNat 64 (8*o)) := by
    rw [base]
    exact LowerLeaf.cut_agree cut1 cut2 key (f%12) hs o ho
  simp only [triple9,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := word 0 (by decide)
    rwa [show BitVec.ofNat 64 (8*0) = 0 from rfl,LowerLeaf.add0] at this
  · exact word 1 (by decide)
  · exact word 2 (by decide)
  · exact word 3 (by decide)
  · exact word 4 (by decide)
  · exact word 5 (by decide)
  · exact word 6 (by decide)
  · exact word 7 (by decide)
  · exact word 8 (by decide)

/-- With `LeafFlags`, one preparation describes every leaf run. -/
theorem leafFunction' (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) :
    LeafFunction seed q p l :=
  leafFunction (leafDet seed q p l) (leafFlags seed q p l)

#print axioms leafDet
#print axioms leafFunction'
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
