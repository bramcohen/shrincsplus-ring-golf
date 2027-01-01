import Uniform2752NonceOwnerTree

/-! See ReaderOwnerPeer2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer (Entry Tree Snapshot Outside)
open Stores.OwnerOffer.Callback (Done)
open Cache (Slot)
open Live (OwnerView At)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {D : ℕ} {s t i j : MachineState} {x : Paid} {h : Height}
  {A c : ℕ → ℕ} {L : Finset (Slot h)} {l : Tree} {a : BitVec 256}

def InTree (D : ℕ) (s : MachineState) :=
  ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D+1 → Entry (ptr s w)

theorem InTree.copy (safe : InTree D s) (e : TreeEq D s i) : InTree D i := by
  intro w lo hi
  rw [← (e w lo hi).1]
  exact safe w lo hi

theorem liveAt (view : OwnerView x A c L s) (count : h.count = 2^(D+1))
    (w : List Bool) (lo : 1 ≤ w.length) (hi : w.length ≤ D+1) :
    ∃ n, 1 ≤ n ∧ n < 2*h.count ∧ At A c n (ptr s w) := by
  obtain ⟨n,b,e,p⟩ := pathAt view count w lo hi
  have pos : 0 < 2^w.length := by positivity
  have up : 2^w.length ≤ h.count := by
    rw [count]
    exact Nat.pow_le_pow_right (by decide) hi
  rw [pow_succ] at e
  exact ⟨n,by omega,by omega,p⟩

theorem inside (view : OwnerView x A c L s) (count : h.count = 2^(D+1)) :
    InTree D s := by
  intro w lo hi
  obtain ⟨_,b,e,p⟩ := liveAt view count w lo hi
  exact (p.occupied view.lane.layout b e).entry view.lane.layout.inv

def Same (s t : MachineState) (p : Word) :=
  s.getMem p = t.getMem p ∧ s.getMem (p+8) = t.getMem (p+8) ∧
  Lower.children s p = Lower.children t p

theorem walk (left : s.getReg .x17 = t.getReg .x17) (right : s.getReg .x18 = t.getReg .x18)
    (read : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D+1 → Same s t (ptr s w)) :
    TreeEq D s t := by
  intro w lo hi
  induction w using List.reverseRecOn with
  | nil => simp at lo
  | append_singleton w b ih =>
    have addr : ptr s (w ++ [b]) = ptr t (w ++ [b]) := by
      by_cases e : w = []
      · subst w
        cases b
        · exact left
        · exact right
      have len := List.length_pos_of_ne_nil e
      have prev := ih len (by simp only [List.length_append,List.length_singleton] at hi; omega)
      rw [ptr_append s len,ptr_append t len,prev.2.2.2]
    refine ⟨addr,?_⟩
    rw [← addr]
    exact read _ lo hi

theorem preserved (done : Done l s i a) {p : Word} (ok : Entry p) : Same s i p := by
  obtain ⟨lo,hi,_⟩ := ok
  have high (q : Word) (big : 0x104000 ≤ q.toNat) : i.getMem q = s.getMem q := by
    refine done.frame q ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
      rintro rfl <;> exact absurd big (by decide)
  have next : 0x104000 ≤ (p+8).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have last : 0x104000 ≤ (p+16).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  refine ⟨(high p lo).symm,(high _ next).symm,?_⟩
  unfold Lower.children
  rw [high _ last]

theorem after (done : Done l s i a) (safe : InTree D s) : TreeEq D s i :=
  walk (congrArg Snapshot.left done.snapshot.symm) (congrArg Snapshot.right done.snapshot.symm)
    fun w lo hi => preserved done (safe w lo hi)

theorem before (done : Done l s i a) (safe : InTree D i) : TreeEq D s i := by
  apply TreeEq.symm
  refine walk (congrArg Snapshot.left done.snapshot) (congrArg Snapshot.right done.snapshot) ?_
  intro w lo hi
  obtain ⟨f,g,d⟩ := preserved done (safe w lo hi)
  exact ⟨f.symm,g.symm,d.symm⟩

theorem across (peer : PeerView x h A c L s t j)
    (count : h.count = 2^(D+1)) : TreeEq D s j := by
  refine walk (peer.roots.left.symm.trans (congrArg Snapshot.left peer.done.snapshot.symm))
    (peer.roots.right.symm.trans (congrArg Snapshot.right peer.done.snapshot.symm)) ?_
  intro w lo hi
  obtain ⟨n,b,e,p⟩ := liveAt peer.view count w lo hi
  obtain ⟨f,g,_⟩ := preserved peer.done (inside peer.view count w lo hi)
  refine ⟨Eq.trans ?_ f,Eq.trans ?_ g,peer.copied p b e⟩
  · obtain ⟨k,lt,addr⟩ := p
    rw [addr]
    exact (peer.book.rows n b e k lt).low.symm
  · obtain ⟨k,lt,addr⟩ := p
    rw [addr]
    have eq := (peer.book.rows n b e k lt).high.symm
    unfold Signer.OwnerTip.w at eq ⊢
    simp only [BitVec.ofNat_add] at eq ⊢
    exact eq

#print axioms InTree.copy
#print axioms liveAt
#print axioms inside
#print axioms walk
#print axioms preserved
#print axioms after
#print axioms before
#print axioms across
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
