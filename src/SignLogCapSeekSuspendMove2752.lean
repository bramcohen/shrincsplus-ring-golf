import SignLogCapSeekSuspend2752
import SignLogCapSeekBounds2752

/-! The suspension invariant moves across any step that keeps memory from 0x104000 up and
the frame words other than the root STEP / CUR doubleword (suspended_move of
docs/reduction/SignLogSeekInvariant2752.md). The filters are compared only on the indices
each parked frame visits; `sizes` bounds them by the child counts. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {s t : M} {l : Tree} {n : Counts}

/-- What a move must keep: memory from 0x104000 up, and frame words from 0x101000 up
other than 0x101058. -/
structure SlotKeep (s t : M) : Prop where
  slots : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q
  frames : ∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q

private theorem flatMap_congr' {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem tag_keep (k : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q) {i a : ℕ} (hi : i < 2^(height l+1)) (ha : a < cap l i) :
    tag l t i a = tag l s i a :=
  rd_slot k l hi ha (by decide)

theorem agrees_keep (k : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q) {i : ℕ} (hi : i < 2^height l) {a b : ℕ}
    (ha : a < cap l (2*i)) (hb : b < cap l (2*i+1)) :
    agrees l t i (a,b) = agrees l s i (a,b) := by
  have h2 : 2*i+1 < 2^(height l+1) := by rw [Nat.pow_succ]; omega
  unfold agrees
  rw [tag_keep k (by omega) ha,tag_keep k h2 hb]

/-- A batch whose half-step and scan length are within the counts is unchanged. -/
theorem batch_keep (k : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q) {i : ℕ} (hi : i < 2^height l)
    {a r : ℕ} (left : (a+2)/2 ≤ cap l (2*i)) (right : (a+1)/2 ≤ cap l (2*i+1))
    (hr : r ≤ widthAt a) :
    batch l t i a r = batch l s i a r := by
  unfold batch
  apply List.filter_congr
  intro x hx
  simp only [List.mem_map,List.mem_range] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  unfold orient widthAt at *
  split
  · exact agrees_keep k hi (by omega) (by omega)
  · exact agrees_keep k hi (by omega) (by omega)

theorem emitted_keep (k : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q) {i : ℕ} (hi : i < 2^height l)
    {T r : ℕ} (left : (T+2)/2 ≤ cap l (2*i)) (right : (T+1)/2 ≤ cap l (2*i+1))
    (hr : r ≤ widthAt T) :
    emitted l t i T r = emitted l s i T r := by
  unfold emitted
  rw [batch_keep k hi left right hr]
  congr 1
  apply flatMap_congr'
  intro a ha
  simp only [List.mem_range] at ha
  exact batch_keep k hi (by omega) (by omega) le_rfl

theorem linked_keep (k : ∀ q : Word, 0x104000 ≤ q.toNat → t.getMem q = s.getMem q) {i j : ℕ} (hi : i < 2^(height l+1)) (hj : j < cap l i)
    (ab : ℕ × ℕ) : linked l t i j ab ↔ linked l s i j ab := by
  have a : rd t (slot l i j + 16) = rd s (slot l i j + 16) := rd_slot k l hi hj (by decide)
  have b : rd t (slot l i j + 20) = rd s (slot l i j + 20) := rd_slot k l hi hj (by decide)
  unfold linked
  rw [a,b]

theorem Suspended.move (k : SlotKeep s t) (hs : Suspended l n s) : Suspended l n t := by
  intro i hn
  obtain ⟨c,e4,park⟩ := hs i hn
  have h128 : i < 128 := lt_of_lt_of_le hn.2 (nodes_le l)
  have ne1 : i ≠ 1 := by have := hn.1; omega
  have F (c : ℕ) (hc : c < 64) := rd_frame k.frames i c (by have := hn.1; omega) h128 hc (.inl ne1)
  refine ⟨c,(F 4 (by decide)).trans e4,fun top => ?_⟩
  have h2 : 2*i+1 < 2^(height l+1) := by rw [Nat.pow_succ]; omega
  have cl := (hs (2*i) ⟨by have := hn.1; omega,by omega⟩).1
  have cr := (hs (2*i+1) ⟨by have := hn.1; omega,h2⟩).1
  rcases park top with ⟨z,sz,e24,e28⟩|⟨T,r,sz,rlt,ag,e24,e28,len,links⟩
  · exact .inl ⟨z,sz,(F 24 (by decide)).trans e24,(F 28 (by decide)).trans e28⟩
  · obtain ⟨sl,sr⟩ := sz
    have left : (T+2)/2 ≤ cap l (2*i) := by omega
    have right : (T+1)/2 ≤ cap l (2*i+1) := by omega
    have same := emitted_keep (r := r+1) k.slots top left right (by unfold widthAt at *; omega)
    refine .inr ⟨T,r,⟨sl,sr⟩,rlt,?_,(F 24 (by decide)).trans e24,(F 28 (by decide)).trans e28,?_,?_⟩
    · have eq : agrees l t i (orient T r) = agrees l s i (orient T r) := by
        unfold widthAt at rlt
        unfold orient
        split
        · exact agrees_keep k.slots top (by omega) (by omega)
        · exact agrees_keep k.slots top (by omega) (by omega)
      rw [eq]
      exact ag
    · change (emitted l t i T (r+1)).length = n i
      rw [same]
      exact len
    · intro j ab e
      change (emitted l t i T (r+1))[j]? = some ab at e
      rw [same] at e
      have lt : j < n i := by
        have := (List.getElem?_eq_some_iff.mp e).1
        rw [len] at this
        exact this
      exact (linked_keep k.slots hn.2 (by omega) ab).mpr (links j ab e)

#print axioms tag_keep
#print axioms agrees_keep
#print axioms batch_keep
#print axioms emitted_keep
#print axioms linked_keep
#print axioms Suspended.move
end Alias29.U2752.LogHeads.Bucket.Site.S11
