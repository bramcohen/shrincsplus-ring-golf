import HT3LaunchAfterAppendCalls
import HT3LaunchLazyLoaded2752

/-! The third call after frame 64, from the two official loader paths. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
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

variable {m : Mode} {h : Hash} {s x z y t f : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i k j : Nat}

/-- At the third call, a miss hashes the second pair at 128. A match
first crosses to 521 in 39 ordinary steps and hashes its nonce-zero tip. -/
theorem Advanced.third (b : Advanced m h s x z y t f i k j) (r : Loaded m h seed ra sp s) :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ TopHash.header t = 0x10003200 ∧
      CallTrace m h t f j [TopHash.packet (TopHash.pairWords t)]) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ ∃ u, Steps m.image t 39 39 u ∧
      TopHash.header u = 0x93100 ∧ TopHash.nonce u = 0 ∧
      CallTrace m h t f j [TopHash.packet (TopHash.tipWords u)]) := by
  rcases b.result with ⟨miss,_,_,_,eq,_,pair,_⟩ | ⟨hit,_,eq,u,front,cross,run,_⟩
  · exact .inl ⟨miss,pair.header,CallTrace.pair pair.ready pair.pc b.run (by omega)⟩
  have layout : tipAt (rightWrites upperWrites 260) 521 0x4bc7f8 := by
    unfold tipAt emptyAt slotOK Fits untouched
    decide +kernel
  have next := cross.next
  have fresh521 := fresh next r layout
  obtain ⟨_,steps,pc,_,_,ready,_,_,_,words⟩ := fresh521.enter
  have call := CallTrace.tip steps ready pc run (by decide)
  rw [words] at call
  refine .inr ⟨hit,u,front,?_,fresh521.nonce,?_⟩
  · obtain ⟨_,_,_,_,_,_,heap,mem⟩ := next.live.installed r next.link
    rw [TopHash.header, next.frame, mem _ (by unfold untouched; decide +kernel),
      (heap.readback 521 (by decide) (by decide)).header]
    decide +kernel
  rw [eq]
  exact (CallTrace.steps front).trans call

/-- All three serialized tags in order, up to the 380,740th block in
`Lazy.keygen` and `Lazy.signer`. -/
theorem Advanced.tags (b : Advanced m h s x z y t f i k j) (r : Loaded m h seed ra sp s) :
    ∃ p q v : Query, CallTrace m h z f (k+j) [p,q,v] ∧
      p.blocks = 1 ∧ q.blocks = 1 ∧ v.blocks = 1 ∧
      (p.2.toNat % 4096, q.2.toNat % 4096, v.2.toNat % 4096) =
        if label x 0x3c5790 = label x 0x3c3030 then (512,256,256) else (256,512,512) := by
  obtain ⟨p,q,first,one,two,tags⟩ := b.prior.tags r
  rcases b.third r with ⟨miss,header,last⟩ | ⟨hit,u,_,header,_,last⟩
  · refine ⟨p,q,_,first.trans last,one,two,rfl,?_⟩
    rw [if_neg miss, Prod.mk.injEq] at tags
    rw [if_neg miss, tags.1, tags.2, CallTrace.packet_tag, TopHash.pairWords, header]
    rfl
  · refine ⟨p,q,_,first.trans last,one,two,rfl,?_⟩
    rw [if_pos hit, Prod.mk.injEq] at tags
    rw [if_pos hit, tags.1, tags.2, CallTrace.packet_tag, TopHash.tipWords, TopHash.tipHeader,
      header, CallTrace.tip_tag]
    rfl

/-- Extend a path predicate back across all three calls when it accepts
the two one-block tags. -/
theorem Advanced.clean (b : Advanced m h s x z y t f i k j) (r : Loaded m h seed ra sp s)
    (P : Query → Prop) (accept : ∀ q : Query, q.blocks = 1 →
      q.2.toNat % 4096 = 256 ∨ q.2.toNat % 4096 = 512 → P q) :
    let path := fun p : OracleComp HashSpec Execution =>
      OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ next (h q)) p
    ∀ fuel, path (Riscv.execute m.image fuel f) →
      path (Riscv.execute m.image (fuel+(k+j)) z) := by
  obtain ⟨p,q,v,trace,one,two,three,tags⟩ := b.tags r
  apply trace.propagate
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons]
  refine ⟨accept p one ?_,accept q two ?_,accept v three ?_,
    fun _ hq => False.elim (List.not_mem_nil hq)⟩
  all_goals split at tags <;> simp only [Prod.mk.injEq] at tags <;> tauto

#print axioms Advanced.third
#print axioms Advanced.tags
#print axioms Advanced.clean
end Alias29.U2752.HT3.Launch.Group.Lazy
