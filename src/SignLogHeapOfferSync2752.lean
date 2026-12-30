import SignLogHeapRootOffer2752
import SignUpperTree

/-!
One offer at a common root hit (setup note §2, "One round", piece C).

Two runs whose searches end at root hits of one heap `H` (`RootHit.same` gives the same `x17`,
`x18`) issue the same offer query and take the same callback branch, when the words the offer
reads outside the heap agree.

* `Side l s₁ s₂`: the joint frame the offer reads outside the heap: the decoded digit word at
  `(parent l).offset`, the shifted parent `mem[4320] >>> (parent l).shift` (the full 4320 words
  may differ), the target `0x18f0`, the refusal count `0x18f8` and the offer count `0xb2010`.
  It is the named hypothesis of this module (piece D/Side discharges it from the stage inputs).
* `Same u t`: equal registers and memory (the relation `Outcome.stop` gives between the search
  end and the offer entry). `Side.congr` moves `Side` along `Same` on both sides.
* `RootHit.slots`: both operand addresses are record slots `recAddr l j k` with `k` below the
  occupancy of child `j`.
* `query_eq`: equal offer queries, from `Side`, `RootHit.same` and `Realizes.recs` (the four payload
  words are the records' `lo`, `hi`).
* `status_eq`: the status word reads only the target and the refusal count.
* `offer_sync`: two completed callbacks (`Callback.Completed`) at two offer entries with equal
  query, equal status function, equal count and equal veto bit take the same branch
  (`exit_sync`).

Jointly satisfiable: `Side l s s` and `Same s s` hold for every state.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Signer.Scan.Stores.UpperOffer (Pair Entry regs Tree Children count words)
open Signer.Scan.Stores.UpperOffer.Callback (Veto status drawn Completed)
open LowerFrames (choose w count addr base addr_nat seekPC length resumePC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I I₁ I₂ : Inputs} {H : Heap} {s t t₁ t₂ : MachineState}

/-- The words one offer reads outside the heap agree. -/
structure Side (l : Layer) (s₁ s₂ : MachineState) : Prop where
  digit : s₁.getMem (parent l).offset = s₂.getMem (parent l).offset
  parent : s₁.getMem 4320 >>> (parent l).shift = s₂.getMem 4320 >>> (parent l).shift
  target : s₁.getMem 0x18f0 = s₂.getMem 0x18f0
  pad : s₁.getMem 0x18f8 = s₂.getMem 0x18f8
  count : count s₁ = count s₂

/-- Equal registers and memory. -/
def Same (u t : MachineState) : Prop := (∀ x, u.getReg x = t.getReg x) ∧ u.mem = t.mem

theorem Same.mem {u : MachineState} (e : Same u t) (a : Word) : u.getMem a = t.getMem a := by
  unfold MachineState.getMem
  rw [e.2]

theorem Same.word32 {u : MachineState} (e : Same u t) (a : Word) :
    u.getWord32 a = t.getWord32 a := by
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,e.mem]

theorem Side.refl (l : Layer) (s : MachineState) : Side l s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Side.congr {u₁ u₂ : MachineState} (sd : Side l t₁ t₂) (e₁ : Same u₁ t₁)
    (e₂ : Same u₂ t₂) : Side l u₁ u₂ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e₁.mem,e₂.mem]; exact sd.digit
  · rw [e₁.mem,e₂.mem]; exact sd.parent
  · rw [e₁.mem,e₂.mem]; exact sd.target
  · rw [e₁.mem,e₂.mem]; exact sd.pad
  · unfold Signer.Scan.Stores.UpperOffer.count; rw [e₁.word32,e₂.word32]; exact sd.count

theorem query_congr {u : MachineState} (h : Tree) (e : Same u t) : Signer.Scan.Stores.UpperOffer.query h u = Signer.Scan.Stores.UpperOffer.query h t := by
  unfold Signer.Scan.Stores.UpperOffer.query
  congr 1
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [Signer.Scan.Stores.UpperOffer.words,e.mem,e.1]

/-- Both operand addresses of a root hit are occupied record slots. -/
theorem RootHit.slots (r : RootHit l I H t) :
    (∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      t.getReg .x17 = recAddr l j k) ∧
    (∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      t.getReg .x18 = recAddr l j k) := by
  obtain ⟨y,m,cu,x17,x18⟩ := r.partner
  obtain ⟨k,hk,rfl⟩ := tagged_mem m
  have c4 := count_four l
  have pa2 : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have dr2 : 2 ≤ H.dr 1 ∧ H.dr 1 < count l := by unfold Heap.dr; omega
  have kc : k < capacity l (H.pa 1) := lt_of_lt_of_le hk (r.real.room _ pa2.1 pa2.2)
  have made : H.made none 1 := .inl (by rw [cu]; exact rec_cur_ne pa2.2 kc)
  have d := r.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at d
  have dk : (H.frame 1).step / 2 < (H.frame (H.dr 1)).recs.length := by omega
  have A : ∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      recAddr l (H.pa 1) _ = recAddr l j k := ⟨_,_,hk,pa2.1,pa2.2,rfl⟩
  have B : ∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      recAddr l (H.dr 1) ((H.frame 1).step / 2) = recAddr l j k := ⟨_,_,dk,dr2.1,dr2.2,rfl⟩
  refine ⟨?_,?_⟩
  · rw [x17]; split_ifs
    · exact A
    · exact B
  · rw [x18]; split_ifs
    · exact B
    · exact A

/-- The payload words at an occupied slot are the record's. -/
theorem rec_words {I₁ I₂ : Inputs} (a₁ : Realizes l I₁ H t₁) (a₂ : Realizes l I₂ H t₂)
    {j k : ℕ} (hk : k < (H.frame j).recs.length) (j2 : 2 ≤ j) (jc : j < count l) :
    t₁.getMem (recAddr l j k) = t₂.getMem (recAddr l j k) ∧
      t₁.getMem (recAddr l j k + 8) = t₂.getMem (recAddr l j k + 8) :=
  ⟨(a₁.recs j j2 jc k hk).lo.trans (a₂.recs j j2 jc k hk).lo.symm,
    (a₁.recs j j2 jc k hk).hi.trans (a₂.recs j j2 jc k hk).hi.symm⟩

/-- Two root hits of one heap issue the same offer query. -/
theorem query_eq (r₁ : RootHit l I₁ H t₁) (r₂ : RootHit l I₂ H t₂) (sd : Side l t₁ t₂) :
    Signer.Scan.Stores.UpperOffer.query (parent l) t₁ = Signer.Scan.Stores.UpperOffer.query (parent l) t₂ := by
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same r₁ r₂
  obtain ⟨⟨j,k,hk,j2,jc,a17⟩,⟨j',k',hk',j2',jc',a18⟩⟩ := r₁.slots
  have w17 := rec_words r₁.real r₂.real hk j2 jc
  have w18 := rec_words r₁.real r₂.real hk' j2' jc'
  unfold Signer.Scan.Stores.UpperOffer.query
  congr 1
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [Signer.Scan.Stores.UpperOffer.words]
  · rw [sd.digit]
  · rw [sd.parent]
  · rw [← e17,a17]; exact w17.1
  · rw [← e17,a17]; exact w17.2
  · rw [← e18,a18]; exact w18.1
  · rw [← e18,a18]; exact w18.2

/-- The status word reads only the target and the refusal count. -/
theorem status_eq (sd : Side l t₁ t₂) (h : Tree) (a : BitVec 256) :
    status h t₁ a = status h t₂ a := by
  simp only [status,drawn,sd.target,sd.pad]

/-- Two completed callbacks with one query, status, count and veto bit take the same branch. -/
theorem offer_sync (hash : Hash) {u₁ u₂ v₁ v₂ : MachineState}
    (c₁ : Completed (parent l) u₁ v₁ (hash (Signer.Scan.Stores.UpperOffer.query (parent l) u₁)))
    (c₂ : Completed (parent l) u₂ v₂ (hash (Signer.Scan.Stores.UpperOffer.query (parent l) u₂)))
    (q : Signer.Scan.Stores.UpperOffer.query (parent l) u₁ = Signer.Scan.Stores.UpperOffer.query (parent l) u₂) (sd : Side l u₁ u₂)
    (veto : Veto u₁ ↔ Veto u₂) :
    (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 4 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 4) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 0 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Resume (parent l) u₁ v₁ ∧
        Signer.Scan.Stores.UpperOffer.Callback.Resume (parent l) u₂ v₂ ∧ count u₁ - 1 ≠ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 1 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 1 ∧ ¬ Veto u₁ ∧
        Children u₁ (regs u₁) v₁ ∧ Children u₂ (regs u₂) v₂) := by
  have e₂ := c₂.exit
  rw [← q,← status_eq sd] at e₂
  exact exit_sync c₁.exit e₂ sd.count veto

end Alias29.U2752.LogHeap.Logical
