import EvaluatedHashStep
import LeafMarkPlain
import Uniform2752AskedReads
import HT3LaunchAfterAppendLoaded2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LeafMark (Mode Runs)
section
open Uniform2752.Asked (calls calls_bind)
variable {m : Mode} {h : Hash} {s t u : MachineState} {j k c d : Nat}

structure CallTrace (m : Mode) (h : Hash) (s t : MachineState) (k : Nat) (xs : List Query) :
    Prop where
  path : ∀ fuel, calls h (Riscv.execute m.image (fuel+k) s) =
    xs ++ calls h (Riscv.execute m.image fuel t)

theorem CallTrace.trans {xs ys : List Query} (p : CallTrace m h s t j xs)
    (q : CallTrace m h t u k ys) : CallTrace m h s u (j+k) (xs++ys) := by
  constructor
  intro fuel
  rw [Nat.add_comm j k, ← Nat.add_assoc, p.path, q.path, List.append_assoc]

private theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    calls h (f <$> p) = calls h p := by
  rw [map_eq_bind_pure_comp, calls_bind, Function.comp_apply, Uniform2752.Asked.calls_pure, List.append_nil]

theorem CallTrace.steps (p : Steps m.image s k c t) : CallTrace m h s t k [] := by
  constructor
  intro fuel
  rw [p.execute, calls_map, List.nil_append]

private theorem ordinary (im : Image) (h : Hash) : ∀ n s,
    let r := evalWithAnswerFn h (Riscv.execute im n s)
    r.exit = .unfinished → r.compressions = 0 → Steps im s n r.cycles r.state := by
  intro n
  induction n with
  | zero => intro s _ _ _; exact Steps.refl s
  | succ n ih =>
    intro s
    dsimp only
    unfold Riscv.execute
    split
    · intro e; contradiction
    · split
      · intro _ hz
        exfalso
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hz
        change ((evalWithAnswerFn h (Riscv.execute im n _)).charge _
          (hashInput s).blocks).compressions = 0 at hz
        simp only [Execution.charge, Query.blocks] at hz
        omega
      · split
        · intro e
          change (if _ then Exit.success else Exit.failure) = .unfinished at e
          split at e <;> contradiction
        · intro e; contradiction
    · split
      · intro e; contradiction
      · rename_i hf _ next hs
        rw [evalWithAnswerFn_bind]
        intro e hz
        change ((evalWithAnswerFn h (Riscv.execute im n next)).charge _ 0).compressions = 0 at hz
        exact Steps.step hf hs (ih next e (by simpa [Execution.charge] using hz))

theorem CallTrace.single {q : Query} (prep : Steps m.image s j d u)
    (op : fetch m.image u = some (.base .ECALL)) (mode : u.getReg .x5 = 0)
    (ok : hashArgumentsValid u = true) (input : hashInput u = q)
    (run : Runs m h s t k c 1) (enough : j < k) : CallTrace m h s t k [q] := by
  let n := k - (j+1)
  let v := writeHash u (h q)
  let y := evalWithAnswerFn h (Riscv.execute m.image n v)
  have ex := run 0
  rw [show 0+k = n+1+j by unfold n; omega, prep.execute, evalWithAnswerFn_map,
    evaluated_hash_step h n op mode ok, input] at ex
  have unfinished : y.exit = .unfinished := congrArg Execution.exit ex
  have dest : y.state = t := congrArg Execution.state ex
  have count := congrArg Execution.compressions ex
  change 0 + (q.blocks + y.compressions) = 1 + 0 at count
  have silent : y.compressions = 0 := by unfold Query.blocks at count; omega
  have tail : Steps m.image v n y.cycles y.state := ordinary m.image h n v unfinished silent
  rw [dest] at tail
  constructor
  intro fuel
  rw [show fuel+k = (fuel+n+1)+j by unfold n; omega, prep.execute, calls_map,
    execute_hash (fuel+n) op mode ok, input, calls_bind, calls_map]
  change q :: calls h (Riscv.execute m.image (fuel+n) v) = _
  rw [tail.execute, calls_map]
  rfl
end
section
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
variable {m : Mode} {h : Hash} {s u v x z t w : MachineState}
  {seed : BitVec 128} {ra sp a d : Word} {i j k n c : Nat}

theorem CallTrace.pair (ready : TopHash.PairReady t) (pc : t.pc = loc (seek m) 99)
    (run : Runs m h t u k c 1) (enough : 13 < k) :
    CallTrace m h t u k [TopHash.packet (TopHash.pairWords t)] := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have q := ready.call code.hash here
  exact CallTrace.single q.prep q.op q.ports.mode q.valid q.input run enough

theorem CallTrace.tip (prep : Steps m.image s j j u) (ready : TopHash.TipReady u)
    (pc : u.pc = rightPC m) (run : Runs m h s t k c 1) (enough : j+30 < k) :
    CallTrace m h s t k [TopHash.packet (TopHash.tipWords u)] := by
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have q := ready.call code pc
  exact CallTrace.single (prep.trans q.prep) q.op q.ports.mode q.valid q.input run enough

private theorem Offered.call (b : Offered m h u v j a d n) (prep : Steps m.image z i i u)
    (run : Runs m h z t k c 1) (enough : i+6+30 < k) :
    CallTrace m h z t k [TopHash.packet (TopHash.tipWords u)] := by
  obtain ⟨y,steps,pc,keep,words,_,p,parsed,_,entry⟩ := b.trace
  have frame : y.getReg .x4 = u.getReg .x4 := by
    rw [← parsed.regs .x4 (by decide), ← entry.kept .x4 (by decide), b.frame, b.input.frame]
  have triple : TopHash.triple y = TopHash.triple u := by
    rw [TopHash.triple, frame, show y.getMem = u.getMem from keep.mem]; rfl
  have ports := b.input.ready
  have ready : TopHash.TipReady y :=
    ⟨⟨(keep.regs _ (by decide)).trans ports.mode,(keep.regs _ (by decide)).trans ports.src,
      (keep.regs _ (by decide)).trans ports.bytes,(keep.regs _ (by decide)).trans ports.dst,
      (keep.regs _ (by decide)).trans ports.radix⟩,
      frame.symm ▸ ports.nodeFrame, triple.symm ▸ ports.nodes⟩
  rw [← words]
  exact CallTrace.tip (prep.trans steps) ready pc run enough

private theorem AfterRefill.miss_call (b : AfterRefill m h s x z t i)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    CallTrace m h z t i [TopHash.packet (reloadWords s)] := by
  obtain ⟨_,_,_,_,_,eq,_,compared⟩ := b.outcome.resolve_right (fun hit => miss hit.1)
  obtain ⟨_,_,prep,_,words,_,_,_,out⟩ := compared.source.trace
  rw [← words]
  exact out.offer.call prep b.run (by omega)

private theorem AfterRefill.hit_call (b : AfterRefill m h s x z t i)
    (r : Loaded m h seed ra sp s) (hit : label x 0x3c5790 = label x 0x3c3030) :
    TopHash.header z = 0x20003200 ∧
      CallTrace m h z t i [TopHash.packet (TopHash.pairWords z)] := by
  obtain ⟨_,_,_,_,_,_,_,dec⟩ := b.source.trace
  obtain ⟨_,pair,_⟩ := dec.compared.outcome.resolve_right (fun miss => miss.1 hit)
  have group := dec.before.group
  have inputs : EmptyParent x (addr 64) (addr 32) 0x321030 16 :=
    table (j := 64) group.live r group.link (by unfold emptyAt slotOK untouched Fits; decide +kernel)
  obtain ⟨ready,_,_,_⟩ := inputs.prepare pair (by constructor <;> decide) (by constructor <;> decide)
  refine ⟨?_,CallTrace.pair ready pair.pc b.run (by have := b.cost; omega)⟩
  obtain ⟨_,_,_,_,_,_,heap,mem⟩ := dec.live.installed r (by unfold writes64; decide +kernel)
  rw [TopHash.header, dec.compared.frame, mem _ (by unfold untouched; decide +kernel),
    (heap.readback 64 (by decide) (by decide)).header]
  decide +kernel

theorem AfterAppend.calls (b : AfterAppend m h s x z t w i k) (r : Loaded m h seed ra sp s) :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ TopHash.header t = 0x3200 ∧
      CallTrace m h z w k [TopHash.packet (reloadWords s),
        TopHash.packet (refillWords s t (h (TopHash.packet (reloadWords s))))]) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ TopHash.header z = 0x20003200 ∧
      TopHash.header t = 0x83100 ∧ TopHash.nonce t = 0 ∧
      CallTrace m h z w k [TopHash.packet (TopHash.pairWords z),
        TopHash.packet (TopHash.tipWords t)]) := by
  rcases b.outcome with ⟨miss,v,u,eq,ret,above⟩ | ⟨hit,eq,next,run,_⟩
  · have first := b.source.miss_call miss
    have second := CallTrace.pair ret.input.ready ret.input.pc ret.append.run (by omega)
    rw [ret.words] at second
    refine .inl ⟨miss,ret.input.header,?_⟩
    rw [eq]
    exact (first.trans second).trans (CallTrace.steps above.steps)
  · obtain ⟨_,cost,_⟩ := b.source.outcome.resolve_left (fun miss => miss.1 hit)
    obtain ⟨header,first⟩ := b.source.hit_call r hit
    have fresh520 := fresh next.toSeeking r layout520
    obtain ⟨_,steps,pc,_,_,ready,_,_,_,words⟩ := fresh520.enter
    have second := CallTrace.tip steps ready pc run (by decide)
    rw [words] at second
    refine .inr ⟨hit,header,?_,fresh520.nonce,?_⟩
    · obtain ⟨_,_,_,_,_,_,heap,mem⟩ := next.live.installed r next.link
      rw [TopHash.header, next.frame, mem _ (by unfold untouched; decide +kernel),
        (heap.readback 520 (by decide) (by decide)).header]
      decide +kernel
    rw [eq, show 212 = i+72 by omega]
    exact first.trans second

theorem CallTrace.packet_tag (words : Nat → Word) :
    (TopHash.packet words).2.toNat % 4096 = (words 0).toNat % 4096 := by
  open ShrincsGolfCandidate.S2795.Wire in
    have hw := query_word 1 le_rfl words (j := 0) (by decide)
    unfold unpackWord at hw
    have h := congrArg BitVec.toNat hw
    rw [BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero] at h
    rw [← h, Nat.mod_mod_of_dvd _ (by decide)]
    rfl

theorem CallTrace.tip_tag (head nonce a b c : Word) :
    (head ||| (nonce <<< (33 : Nat)) ||| (a <<< (40 : Nat)) |||
      (b <<< (41 : Nat)) ||| (c <<< (42 : Nat))).toNat % 4096 = head.toNat % 4096 := by
  have low : (head ||| (nonce <<< (33 : Nat)) ||| (a <<< (40 : Nat)) |||
      (b <<< (41 : Nat)) ||| (c <<< (42 : Nat))).setWidth 12 = head.setWidth 12 := by
    ext i hi
    simp [BitVec.getElem_setWidth]
  have same := congrArg BitVec.toNat low
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at same
  exact same

theorem AfterAppend.tags (b : AfterAppend m h s x z t w i k) (r : Loaded m h seed ra sp s) :
    ∃ p q : Query, CallTrace m h z w k [p,q] ∧ p.blocks = 1 ∧ q.blocks = 1 ∧
      (p.2.toNat % 4096, q.2.toNat % 4096) =
        if label x 0x3c5790 = label x 0x3c3030 then (512,256) else (256,512) := by
  rcases b.calls r with ⟨miss,_,path⟩ | ⟨hit,header,tip,_,path⟩
  · refine ⟨_,_,path,rfl,rfl,?_⟩
    rw [if_neg miss, CallTrace.packet_tag, CallTrace.packet_tag, reloadWords, refillWords]
    exact Prod.ext (CallTrace.tip_tag 0x3100 1 (s.getMem 0x80010) (s.getMem 0x80028) (s.getMem 0x80040)) rfl
  · refine ⟨_,_,path,rfl,rfl,?_⟩
    rw [if_pos hit, CallTrace.packet_tag, CallTrace.packet_tag, TopHash.pairWords, header,
      TopHash.tipWords, TopHash.tipHeader, tip, CallTrace.tip_tag]
    rfl

private theorem all_calls {α : Type} (h : Hash) (P : Query → Prop) (p : OracleComp HashSpec α) :
    OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ next (h q)) p ↔
      ∀ q ∈ Uniform2752.Asked.calls h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact ⟨fun _ _ hq => False.elim (List.not_mem_nil hq),fun _ => trivial⟩
  | query_bind q k ih =>
    rw [show Uniform2752.Asked.calls h (HashSpec.query q >>= k) =
      q :: Uniform2752.Asked.calls h (k (h q)) from rfl, List.forall_mem_cons, ← ih (h q)]
    rfl

theorem CallTrace.propagate {xs : List Query} (trace : CallTrace m h z w k xs)
    (P : Query → Prop) (ok : ∀ q ∈ xs, P q) :
    let path := fun p : OracleComp HashSpec Execution =>
      OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ next (h q)) p
    ∀ fuel, path (Riscv.execute m.image fuel w) →
      path (Riscv.execute m.image (fuel+k) z) := by
  dsimp only
  intro fuel
  rw [all_calls, all_calls, trace.path, List.forall_mem_append]
  exact fun tail => ⟨ok,tail⟩

theorem AfterAppend.clean (b : AfterAppend m h s x z t w i k) (r : Loaded m h seed ra sp s)
    (P : Query → Prop) (accept : ∀ q : Query, q.blocks = 1 →
      q.2.toNat % 4096 = 256 ∨ q.2.toNat % 4096 = 512 → P q) :
    let path := fun p : OracleComp HashSpec Execution =>
      OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ next (h q)) p
    ∀ fuel, path (Riscv.execute m.image fuel w) →
      path (Riscv.execute m.image (fuel+k) z) := by
  obtain ⟨p,q,trace,one,two,tags⟩ := b.tags r
  apply trace.propagate
  rw [List.forall_mem_cons, List.forall_mem_cons]
  refine ⟨accept p one ?_,accept q two ?_,fun _ hq => False.elim (List.not_mem_nil hq)⟩
  all_goals split at tags <;> simp only [Prod.mk.injEq] at tags <;> tauto
end
section
open Uniform2752.Asked (calls calls_bind calls_pure)
variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {p c b i k : Nat}

private theorem calls_split (im : Image) (h : Hash) : ∀ n s,
    let r := evalWithAnswerFn h (Riscv.execute im n s)
    r.exit = .unfinished → ∀ fuel,
      calls h (Riscv.execute im (fuel+n) s) =
        calls h (Riscv.execute im n s) ++ calls h (Riscv.execute im fuel r.state) := by
  intro n
  induction n with
  | zero => intro s _ _ fuel; rfl
  | succ n ih =>
    intro s
    dsimp only
    intro e fuel
    rw [Nat.add_succ]
    revert e
    rw [Riscv.execute.eq_2 im s n, Riscv.execute.eq_2 im s (fuel+n)]
    split
    · intro e; contradiction
    · split
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
        intro e
        simp only [calls_bind, calls_pure, List.append_nil]
        let next := writeHash s (h (hashInput s))
        change (hashInput s) :: calls h (Riscv.execute im (fuel+n) next) = _
        exact congrArg (List.cons (hashInput s)) (ih next e fuel)
      · split
        · intro e
          change (if _ then Exit.success else Exit.failure) = .unfinished at e
          split at e <;> contradiction
        · intro e; contradiction
    · split
      · intro e; contradiction
      · rename_i next _
        rw [evalWithAnswerFn_bind]
        intro e
        simp only [calls_bind, calls_pure, List.append_nil]
        exact ih next e fuel

theorem CallTrace.of_run (run : Runs m h s z p c b) :
    CallTrace m h s z p (calls h (Riscv.execute m.image p s)) := by
  have ex := run 0
  rw [Nat.zero_add] at ex
  have e : (evalWithAnswerFn h (Riscv.execute m.image p s)).exit = .unfinished :=
    congrArg Execution.exit ex
  have dest : (evalWithAnswerFn h (Riscv.execute m.image p s)).state = z :=
    congrArg Execution.state ex
  constructor
  intro fuel
  rw [calls_split m.image h p s e fuel, dest]

def ImageReadout (m : Mode) (h : Hash) (s : MachineState) : Prop :=
  ∃ z w p c k, ∃ q₁ q₂ : Query,
    Runs m h s z p c 380737 ∧ Runs m h s w (p+k) (c+(k+294)) 380739 ∧ p+k ≤ CYCLE_LIMIT ∧
    q₁.1 = 0 ∧ q₂.1 = 0 ∧
    (q₁.2.toNat % 4096, q₂.2.toNat % 4096) ∈ [(512,256),(256,512)] ∧
    calls h (Riscv.execute m.image CYCLE_LIMIT s) =
      calls h (Riscv.execute m.image p s) ++ [q₁,q₂] ++
        calls h (Riscv.execute m.image (CYCLE_LIMIT-(p+k)) w)

theorem AfterAppend.readout {start : MachineState} (a : AfterAppend m h s x z t w i k)
    (r : Loaded m h seed ra sp s) (front : Runs m h start z p c 380737)
    (bound : p+k ≤ CYCLE_LIMIT) : ImageReadout m h start := by
  obtain ⟨u,v,trace,one,two,tags⟩ := a.tags r
  refine ⟨z,w,p,c,k,u,v,front,LeafAll.join front a.run,bound,Nat.succ.inj one,
    Nat.succ.inj two,?_,?_⟩
  · rw [tags]
    split <;> simp
  have path := ((CallTrace.of_run front).trans trace).path (CYCLE_LIMIT-(p+k))
  rw [Nat.sub_add_cancel bound] at path
  exact path

theorem keygen_readout (sg vf : Image) (sk : SecretKey) (h : Hash) :
    ImageReadout .keygen h (initialState (submission Keygen.Image2752.image sg vf) .keygen sk) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_,r,front,a⟩ := keygen_after_append64 sg vf sk h
  exact a.readout r front (bound.trans (by decide))

theorem signer_readout (kg vf : Image) (sk : SecretKey) (msg : Message) (h : Hash) :
    ImageReadout .sign h (initialState (submission kg Signer.image vf) .sign (sk,msg)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_,r,front,a,_⟩ := signer_after_append64 kg vf sk msg h
  exact a.readout r front (bound.trans (by decide))
end
#print axioms CallTrace.of_run
#print axioms AfterAppend.readout
#print axioms keygen_readout
#print axioms signer_readout
end Alias29.U2752.HT3.Launch.Group
