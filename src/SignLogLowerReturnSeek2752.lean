import SignLogA5Tagged2752
import SignLogHeapLinksStep2752
import SignLogHeapCostBound2752

/-! A common stopping index for every realization of one logical seek.
The per-state witnesses retain the actual elapsed steps and ordered queries. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
  {Inv : Heap → Ledger → Prop} {s t : MachineState}

structure SeekStop (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (c : Config) (n : ℕ) : Prop where
  done : ((succ l I h)^[n] c).phase = .stopped
  early : ∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped
  kept : Inv ((succ l I h)^[n] c).H ((succ l I h)^[n] c).L
  links : Links l ((succ l I h)^[n] c).H
  rows : ∀ p : Place, I.tree.toNat = treeNumber p l → HeapRows p l (trail l I h c n)
  length : (trail l I h c n).length ≤ 2 * freeSlots l c.H
  space : (trail l I h c n).length + 2 * freeSlots l ((succ l I h)^[n] c).H ≤
    2 * freeSlots l c.H + (if ((succ l I h)^[n] c).H.active = 1 then 0 else 2)
  cost : ((succ l I h)^[n] c).L.steps + potential l ((succ l I h)^[n] c).H ≤
    c.L.steps + potential l c.H + 58 +
      (if ((succ l I h)^[n] c).H.active = 1 then 0 else 12 * 320 + 2627)

theorem SeekStop.allowed {Inv : Heap → Ledger → Prop} {c : Config} {n : ℕ}
    (stop : SeekStop l I h Inv c n) (p : Place) (tree : I.tree.toNat = treeNumber p l) :
    heapAllowed p l (trail l I h c n) :=
  (stop.rows p tree).allowed

def SeekRun (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (c : Config) (n : ℕ) (s : MachineState) : Prop :=
  ∃ t k, taggedReal l I Inv ((succ l I h)^[n] c) t ∧
    taggedEnd l I ((succ l I h)^[n] c).H t ∧
    Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
    TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
    k + c.L.steps ≤ ((succ l I h)^[n] c).L.steps

theorem commonSeek (h : Hash) (B : Books l Inv) (at0 : AtSeek l I H s)
    (inv : Inv H L) (sh : Shape l H none) (one : H.active = 1) (lk : Links l H) :
    ∃ n, SeekStop l I h Inv ⟨H,.seek,L⟩ n ∧
      ∀ v, AtSeek l I H v → SeekRun l I h Inv ⟨H,.seek,L⟩ n v := by
  let c : Config := ⟨H,.seek,L⟩
  obtain ⟨n,t,k,dn,early,r,_,_,_,allowed⟩ := taggedSearch l I h Inv H L s B at0 inv sh
  let offer : ∀ G v, RootHit l I G v → RootHit l I G v := fun _ _ a => a
  have init : (detPhases (I := I) (h := h) B offer).Real c s :=
    ⟨⟨at0,inv,sh⟩,fun e => by cases e⟩
  have links := links_reach (c := c) (h := h) (s := s) B offer init lk early n le_rfl
  obtain ⟨space,len⟩ := trace_le (c := c) (h := h) (s := s) B offer init early dn
  have cost := cost_le (H := H) (L := L) (h := h) (s := s) B offer init one early dn
  refine ⟨n,⟨dn,early,r.1.2.1,links,allowed,len,space,le_trans cost ?_⟩,?_⟩
  · apply Nat.add_le_add_left
    split <;> decide
  intro v av
  obtain ⟨m,w,j,dm,before,out,path,tr,cap,_⟩ := taggedSearch l I h Inv H L v B av inv sh
  have eq : m = n := by
    rcases lt_trichotomy m n with lt|eq|gt
    · exact (early m lt dm).elim
    · exact eq
    · exact (before n gt dn).elim
  subst m
  exact ⟨w,j,out,out.2 dn,path,tr,cap⟩

theorem pairedEnd (a : taggedEnd l I H s) (b : taggedEnd l I H t) :
    (H.active ≠ 1 ∧ Realizes l I H s ∧ Realizes l I H t ∧
      s.pc = LogHeads.missPC l ∧ t.pc = LogHeads.missPC l) ∨
    (RootHit l I H s ∧ RootHit l I H t ∧ s.getReg .x17 = t.getReg .x17 ∧
      s.getReg .x18 = t.getReg .x18) := by
  rcases a with ⟨ne,r,pc⟩ | hit
  · rcases b with ⟨_,r',pc'⟩ | hit'
    · exact .inl ⟨ne,r,r',pc,pc'⟩
    · exact (ne hit'.act).elim
  · rcases b with ⟨ne,_,_⟩ | hit'
    · exact (ne hit.act).elim
    · exact .inr ⟨hit,hit',RootHit.same hit hit'⟩

#print axioms commonSeek
#print axioms pairedEnd
end Alias29.U2752.LogHeap.Logical.Traverse
