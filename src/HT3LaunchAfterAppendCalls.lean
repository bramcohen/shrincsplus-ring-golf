import HT3LaunchAfterAppendLoaded2752
import HT3LaunchCallTrace

/-! The two actual HASH packets following frame 64, on either loader path. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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

/-- The miss reloads tip 512 with nonce one and uses the answer in the
frame 256 pair. The hit hashes the frame 64 pair then tip 520 with nonce zero. -/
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

/-- The low twelve bits of the actual one-block queries distinguish the
two orders. The tip nonce and the high limbs leave the tag unchanged. -/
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

/-- A predicate on all calls of a trace extends from any continuation
to the whole run, in the same construct form as the status path. -/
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

/-- The body of the status route's `CleanRuns` for any predicate that
accepts the two tags. The local path predicate unfolds to `PathAll`,
so this statement needs no imports from the status tables. -/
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

#print axioms AfterAppend.calls
#print axioms AfterAppend.tags
#print axioms AfterAppend.clean
#print axioms CallTrace.tip
end Alias29.U2752.HT3.Launch.Group
