import SignLogHeapCostBound2752
import SignLogHeapLinksStep2752
import SignLogHeapResumeSeek2752
import SignLogOfferStart2752

/-!
The deterministic lower search as an offer-loop search (`Offers.Search`, consumed by
`Offers.loop`, `Offers.supply` and `Offers.from_seek`).

* `SearchFrame h l s t qs d`: the three saved words `[0xb2000]`, `[0xb2008]`, `[0xb2010]`, the
  `Safe` frame `Preserved s t`, the pad word `[0x18f8]`, and a loop span
  `Span h l s t B d (B + d)` with `B` the blocks of `qs`.
* `FramedRuns l I h` (**the one named input**): every search from a root seek `AtSeek` with
  `Shape … none` stops first at some `n`, at a state `t` with `Outcome`, a prefix and request list
  `trail … n`, a `SearchFrame` with cycles `d`, and `d + L.steps ≤ (succ^[n] c).L.steps`. It is the
  run form of the per-step frame (`step_frame` / `search_det_frame` of the head-frame note) with
  `Inv` true.
* `query_blocks`, `trail_blocks`: every search request is one block, so `B` is the trail length.
* `quiet_span`: a quiet run of `k ≤ 1` steps is a span with no blocks and at most `4 k` cycles.
* `Ready l I s b o`: a root seek of a heap `H` with `Shape`, `Links`, the tree word at `0xb2008`,
  a positive credit, `2 F(H) ≤ b` and `potential H + 62 (slots s + 1) + 12·320 + 2627 ≤ o`.
* `offerSearch`: `FramedRuns l I h → Offers.Search h p l (Ready l I)`.

Budgets: blocks by `trace_le` (a root end uses at most `2 F − 2 F'`), cycles by `cost_le`
(a root end at most `potential H − potential H' + 58`, plus at most 4 for the jump to the offer;
a miss end at most `potential H + 58 + 12·320 + 2627`). Each resumed round lowers the credit by
one (`debit`), which pays its 62.

The hypotheses are jointly satisfiable: `FramedRuns` is what the per-step frame proves; `Ready`
holds at the first seek of a fresh heap with a large enough `o`.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Stop Again Transfer Preserved Environment slots)
open Uniform2752.Digest (Place)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.Offers (Span Search pad)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {l : Layer} {I : Inputs} {h : Hash} {p : Place}

/-- The frame of one search: saved words, `Safe` words, the pad word, and its loop span. -/
def SearchFrame (h : Hash) (l : Layer) (s t : MachineState) (qs : List Query) (d : ℕ)
    (allowed : Query → Prop := fun _ => True) : Prop :=
  t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 ∧
    t.getMem 0xb2010 = s.getMem 0xb2010 ∧ Preserved s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
    Span h l s t (qs.map (·.blocks)).sum d ((qs.map (·.blocks)).sum + d) allowed

def ledger0 : Ledger := ⟨0,0,0,0,0⟩

/-- The named input: framed deterministic runs from a root seek. -/
def FramedRuns (l : Layer) (I : Inputs) (h : Hash) (allowed : Query → Prop := fun _ => True) : Prop :=
  ∀ (H : Heap) (s : MachineState), AtSeek l I H s → Shape l H none →
    ∃ n t d, ((succ l I h)^[n] ⟨H,.seek,ledger0⟩).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] ⟨H,.seek,ledger0⟩).phase ≠ .stopped) ∧
      Outcome l I ((succ l I h)^[n] ⟨H,.seek,ledger0⟩).H t ∧
      SearchFrame h l s t (trail l I h ⟨H,.seek,ledger0⟩ n) d allowed ∧
      d + ledger0.steps ≤ ((succ l I h)^[n] ⟨H,.seek,ledger0⟩).L.steps

theorem query_blocks (c : Config) : ∀ q ∈ queries l I h c, q.blocks = 1 := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | tip =>
    intro q m
    change q ∈ tipCallsH l I h H at m
    unfold tipCallsH at m
    rcases List.mem_cons.1 m with e | m'
    · subst e; exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks _ _ _
    · unfold extraH at m'
      cases l with
      | ht0 => simp at m'
      | ht1 | ht2 =>
        rw [List.mem_singleton] at m'
        subst m'
        exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks _ _ _
  | matched li ri =>
    intro q m
    change q ∈ [pairQuery l I H li ri] at m
    rw [List.mem_singleton] at m
    subst m
    exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks 1 le_rfl _
  | seek | row | resume _ | stopped =>
    intro q m
    exact absurd m (List.not_mem_nil)

theorem sum_ones {qs : List Query} (e : ∀ q ∈ qs, q.blocks = 1) :
    (qs.map (·.blocks)).sum = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,e q List.mem_cons_self,
      ih (fun x m => e x (List.mem_cons_of_mem _ m)),List.length_cons]
    omega

theorem trail_blocks (c : Config) (n : ℕ) :
    ((trail l I h c n).map (·.blocks)).sum = (trail l I h c n).length := by
  apply sum_ones
  induction n generalizing c with
  | zero => intro q m; exact absurd m (List.not_mem_nil)
  | succ n ih =>
    intro q m
    rcases List.mem_append.1 m with a | b
    · exact query_blocks c q a
    · exact ih _ q b

theorem cycles_le (i : Instruction) : instructionCycles i ≤ 4 := by
  unfold instructionCycles
  split <;> omega

theorem quiet_steps {im : Image} {cut : MachineState → Prop} {s t : MachineState} {k : ℕ}
    (q : SignerLog.Scan.PathWindow.Quiet im cut s t k) :
    ∃ c, Steps im s k c t ∧ k ≤ c ∧ c ≤ 4 * k := by
  induction q with
  | refl => exact ⟨0,.refl _,le_rfl,le_rfl⟩
  | @step s u t n i _ op act _ ih =>
    obtain ⟨c,run,lo,hi⟩ := ih
    have one : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> omega
    have four := cycles_le i
    exact ⟨_,.step op act run,by omega,by omega⟩

theorem quiet_span {s t : MachineState} {k : ℕ}
    (q : SignerLog.Scan.PathWindow.Quiet SignerLog.image (SignerLog.Scan.TargetStages.stop l) s t k)
    (allowed : Query → Prop := fun _ => True) :
    ∃ c, Span h l s t 0 c (0 + c) allowed ∧ c ≤ 4 * k := by
  obtain ⟨c,run,lo,hi⟩ := quiet_steps q
  obtain ⟨pre,tr⟩ := q.sound h
  refine ⟨c,⟨?_,k,[],pre,tr,by omega,fun _ mem => by cases mem⟩,hi⟩
  have := FixedSegment.steps run (FixedSegment.next (image := SignerLog.image) (h := h)
    (post := fun w => w = t) rfl)
  simpa using this

/-- A root seek ready for the offer loop. -/
def Ready (l : Layer) (I : Inputs) (s : MachineState) (b o : ℕ) : Prop :=
  ∃ H, AtSeek l I H s ∧ Shape l H none ∧ Links l H ∧ H.active = 1 ∧
    s.getMem 0xb2008 = I.tree ∧ 0 < slots s ∧ 2 * freeSlots l H ≤ b ∧
    potential l H + 62 * (slots s + 1) + (12 * 320 + 2627) ≤ o

theorem real0 {H : Heap} {s : MachineState} (a : AtSeek l I H s) (sh : Shape l H none) :
    (detPhases (I := I) (h := h) (books_true l) (fun _ _ r => r)).Real ⟨H,.seek,ledger0⟩ s :=
  ⟨⟨a,trivial,sh⟩,fun e => by cases e⟩

theorem debit_slots {u v : MachineState} (ag : Again h l u v) (pos : 0 < slots u) :
    slots v + 1 = slots u := by
  have out := ag.done
  unfold slots at pos ⊢
  rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ Signer.Scan.Stores.UpperOffer.count u from pos),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem offerSearch {allowed : Query → Prop} (fr : FramedRuns l I h allowed) :
    Search h p l (Ready l I) allowed := by
  rintro s b o ⟨H,at0,sh,lk,one,tree,pos,hb,ho⟩ env
  obtain ⟨n,t,d,stop,live,out,⟨w0,w8,w10,pres,pd,span⟩,dle⟩ := fr H s at0 sh
  set c : Config := ⟨H,.seek,ledger0⟩
  have r0 := real0 (h := h) at0 sh
  obtain ⟨TB0,TL⟩ := trace_le (books_true l) (fun _ _ r => r) r0 live stop
  have CB := cost_le (books_true l) (fun _ _ r => r) r0 one live stop
  have LK := links_reach (books_true l) (fun _ _ r => r) r0 lk live n le_rfl
  rw [trail_blocks] at span
  set e := (succ l I h)^[n] c
  have TB : (trail l I h c n).length + 2 * freeSlots l e.H ≤
      2 * freeSlots l H + (if e.H.active = 1 then 0 else 2) := TB0
  have z : ledger0.steps = 0 := rfl
  rw [z] at dle CB
  -- the end of the search to the offer interface
  obtain ⟨u,k,q,kle,stopU,rg,mem,which⟩ := Outcome.stop (p := p) out (by
    intro pc _
    rcases out with ⟨_,mp,_⟩ | rh
    · rw [mp] at pc; exact absurd pc (by cases l <;> decide)
    · exact trail_of_links p rh LK)
  obtain ⟨cq,qspan,cqle⟩ := quiet_span (h := h) (allowed := allowed) q
  have whole := span.thenSpan qspan
  have xs : t.getReg .x2 = 0x18d0 := by
    rcases out with ⟨re,_,_⟩ | rh
    · exact re.regs.state
    · exact rh.real.regs.state
  have umem : ∀ a, u.getMem a = t.getMem a := fun a => by
    unfold MachineState.getMem; rw [mem]
  have tr : Transfer s u := ⟨(rg .x2).trans (xs.trans at0.real.regs.state.symm),
    (umem _).trans w0,(umem _).trans w10,fun x hx => (umem x).trans (pres x hx)⟩
  have slots_eq : slots u = slots s := by
    change (extractWord32 (u.getMem 0xb2010) 0).toNat = (extractWord32 (s.getMem 0xb2010) 0).toNat
    rw [tr.count]
  refine ⟨u,(trail l I h c n).length,d + cq,b - (trail l I h c n).length,o - (d + cq),
    whole.weaken (by omega) (by omega) (by omega),?_,?_,tr,?_,stopU,?_⟩
  · have : (trail l I h c n).length ≤ 2 * freeSlots l H := TL
    omega
  · have pc0 : potential l e.H ≥ 0 := Nat.zero_le _
    split_ifs at CB <;> omega
  · unfold pad; rw [umem,pd]
  · intro v ag
    rcases which with miss | ⟨_,rh⟩
    · exact absurd (miss.symm.trans ag.atOffer) (by cases l <;> decide)
    have same : Same u t := ⟨rg,mem⟩
    have t8 : u.getMem 0xb2008 = I.tree := (umem _).trans (w8.trans tree)
    have av := again_seek rh same ag t8
    have hi : High 0xb2008 := by unfold High; decide
    obtain ⟨aw,ne⟩ := high_away hi
    have v8 : v.getMem 0xb2008 = u.getMem 0xb2008 := ag.done.frame _ aw ne
    have up : 0 < slots u := by rw [slots_eq]; exact pos
    have ds := debit_slots ag up
    rw [if_pos rh.act] at TB CB
    refine ⟨e.H,av,rh.shape,LK,rh.act,v8.trans t8,SignerLog.Scan.Offers.again_slots ag,?_,?_⟩
    · omega
    · rw [slots_eq] at ds
      omega

#print axioms query_blocks
end Alias29.U2752.LogHeap.Logical.Traverse
