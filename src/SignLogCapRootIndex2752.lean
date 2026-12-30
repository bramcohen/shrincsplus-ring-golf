import SignLogCapTree2752
import SignLogCapGeom2752

/-! See docs/reduction/SignLogRootBuckets2752.md. The root index of the
capped search: for each root child j ∈ {2, 3} and each label b below the
root modulus, the head word at LIMIT + 4b and the record links at +28
enumerate exactly the records of j with label b in increasing order; and
a nonzero root cursor is the +28 link of the last offered partner in the
chain of the supplier record's label. Generic in the layer. -/
namespace Alias29.U2752.LogCap.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr w base addr_nat)
open LogHeap (lists capacity modulus limit)
open TopSeek (word)
open Tree (used demand cursor slot)
open Geom (listNat)
set_option autoImplicit false

variable (l : Layer)

/-- The label of the record at x (offset 24). -/
def label (s : MachineState) (x : Word) : Nat := (word s x 24).toNat
/-- The bucket link of the record at x (offset 28). -/
def next (s : MachineState) (x : Word) : Word := word s x 28
/-- The head word of bucket b of frame j, at LIMIT + 4b. -/
def headAt (s : MachineState) (j b : Nat) : Word := word s (limit l j (lists l j)) (4*b)

/-- The used indices of frame j whose record has label b, increasing. -/
def chainIdx (s : MachineState) (j b : Nat) : List Nat :=
  (List.range (used l s j)).filter (fun i => label s (slot l j i) == b)

/-- A head or link word x starts the linked list of records `is` of frame j. -/
def Linked (s : MachineState) (j : Nat) : Word → List Nat → Prop
  | x, [] => x = 0
  | x, i :: is => x = slot l j i ∧ Linked s j (next s (slot l j i)) is

structure Buckets (s : MachineState) (j : Nat) : Prop where
  labels : ∀ i, i < used l s j → label s (slot l j i) < modulus l 1
  chains : ∀ b, b < modulus l 1 → Linked l s j (headAt l s j b) (chainIdx l s j b)

/-- A nonzero root cursor names the +28 link of the last offered partner
in the chain of the supplier's label. With demand σ the supplier is
record σ/2 of frame 2 + σ%2 and the partners are frame 2 + (1 - σ%2). -/
def RootSaved (s : MachineState) : Prop :=
  cursor s 1 ≠ 0 →
    demand s 1 / 2 < used l s (2 + demand s 1 % 2) ∧
    ∃ pre i post,
      chainIdx l s (2 + (1 - demand s 1 % 2))
          (label s (slot l (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ i :: post ∧
        cursor s 1 = slot l (2 + (1 - demand s 1 % 2)) i + 28

structure RootIndex (s : MachineState) : Prop where
  left : Buckets l s 2
  right : Buckets l s 3
  saved : RootSaved l s

/-! ### Transfer -/

/-- The words the root index reads: the root's STEP/CUR dword, the END
dwords of frames 2 and 3, and their list areas. -/
def Area (a : Word) : Prop :=
  a = addr 1 + 24 ∨ a = addr 2 ∨ a = addr 3 ∨
  (listNat l 2 ≤ a.toNat ∧ a.toNat < listNat l 2 + 72 * capacity l 2) ∨
  (listNat l 3 ≤ a.toNat ∧ a.toNat < listNat l 3 + 72 * capacity l 3)

theorem align4 : ∀ b : Fin 128, (alignToDword (BitVec.ofNat 64 (4*b.val))).toNat ≤ 4*b.val := by
  decide +kernel

theorem mod_small (j : Nat) (hj : j = 2 ∨ j = 3) : modulus l 1 ≤ 124 ∧ 4 * modulus l 1 + 8 ≤ 40 * capacity l j := by
  rcases hj with rfl | rfl <;> cases l <;> decide

variable {l} {s t : MachineState}

/-- The words of one root child j the root index reads: its END dword
and its list area. -/
def AreaJ (l : Layer) (j : Nat) (a : Word) : Prop :=
  a = addr j ∨ (listNat l j ≤ a.toNat ∧ a.toNat < listNat l j + 72 * capacity l j)

section frame
variable {j : Nat} (hJ : ∀ a, AreaJ l j a → t.getMem a = s.getMem a)
include hJ

theorem used_eq : used l t j = used l s j := by
  unfold used word
  rw [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero, hJ _ (Or.inl rfl)]

theorem slot24 (hj : j = 2 ∨ j = 3) {i : Nat} (hi : i < capacity l j) :
    t.getMem (slot l j i + 24) = s.getMem (slot l j i + 24) := by
  have hj' : j < 1984 := by omega
  have n := Geom.slot_nat l hj' (Nat.le_of_lt hi)
  have h := Geom.listNat_high l hj'
  apply hJ; right
  unfold slot
  rw [BitVec.toNat_add, n, show (24 : Word).toNat = 24 from rfl]
  omega

theorem label_eq (hj : j = 2 ∨ j = 3) {i : Nat} (hi : i < capacity l j) :
    label t (slot l j i) = label s (slot l j i) := by
  unfold label word
  rw [show alignToDword (BitVec.ofNat 64 24) = 24 from rfl, slot24 hJ hj hi]

theorem next_eq (hj : j = 2 ∨ j = 3) {i : Nat} (hi : i < capacity l j) :
    next t (slot l j i) = next s (slot l j i) := by
  unfold next word
  rw [show alignToDword (BitVec.ofNat 64 28) = 24 from rfl, slot24 hJ hj hi]

theorem head_eq (hj : j = 2 ∨ j = 3) {b : Nat} (hb : b < modulus l 1) :
    headAt l t j b = headAt l s j b := by
  have hj' : j < 1984 := by omega
  obtain ⟨m1, m2⟩ := mod_small l j hj
  have al := align4 ⟨b, by omega⟩
  have ln := Geom.limit_nat l hj'
  have h := Geom.listNat_high l hj'
  simp only at al
  unfold headAt word
  rw [hJ (limit l j (lists l j) + alignToDword (BitVec.ofNat 64 (4*b))) (Or.inr ⟨?_, ?_⟩)] <;>
    rw [BitVec.toNat_add, ln] <;> omega

theorem chainIdx_eq (hj : j = 2 ∨ j = 3) (room : used l s j ≤ capacity l j) (b : Nat) :
    chainIdx l t j b = chainIdx l s j b := by
  unfold chainIdx
  rw [used_eq hJ]
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [label_eq hJ hj (by omega)]

end frame

section root
variable (h1 : t.getMem (addr 1 + 24) = s.getMem (addr 1 + 24))
include h1

theorem demand_eq : demand t 1 = demand s 1 := by
  unfold demand word
  rw [show alignToDword (BitVec.ofNat 64 24) = 24 from rfl, h1]

theorem cursor_eq : cursor t 1 = cursor s 1 := by
  unfold cursor word
  rw [show alignToDword (BitVec.ofNat 64 28) = 24 from rfl, h1]

end root

theorem chainIdx_lt {j b i : Nat} (h : i ∈ chainIdx l s j b) : i < used l s j := by
  unfold chainIdx at h
  rw [List.mem_filter, List.mem_range] at h
  exact h.1

theorem Buckets.frame {j : Nat} (hj : j = 2 ∨ j = 3) (bk : Buckets l s j)
    (room : used l s j ≤ capacity l j) (hJ : ∀ a, AreaJ l j a → t.getMem a = s.getMem a) :
    Buckets l t j := by
  have ue := used_eq hJ
  have lk : ∀ (is : List Nat) (x : Word), (∀ i ∈ is, i < used l s j) →
      Linked l s j x is → Linked l t j x is := by
    intro is
    induction is with
    | nil => intro x _ h; exact h
    | cons i is ih =>
      intro x hall h
      obtain ⟨e, rest⟩ := h
      have hi := hall i (List.mem_cons_self ..)
      refine ⟨e, ?_⟩
      rw [next_eq hJ hj (by omega)]
      exact ih _ (fun k hk => hall k (List.mem_cons_of_mem _ hk)) rest
  refine ⟨fun i hi => ?_, fun b hb => ?_⟩
  · rw [ue] at hi
    rw [label_eq hJ hj (by omega)]
    exact bk.labels i hi
  · rw [head_eq hJ hj hb, chainIdx_eq hJ hj room]
    exact lk _ _ (fun i hi => chainIdx_lt hi) (bk.chains b hb)

theorem area_of_J {j : Nat} (hj : j = 2 ∨ j = 3) {a : Word} (h : AreaJ l j a) : Area l a := by
  rcases hj with rfl | rfl <;> rcases h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem RootIndex.frame (r : RootIndex l s)
    (r2 : used l s 2 ≤ capacity l 2) (r3 : used l s 3 ≤ capacity l 3)
    (hA : ∀ a, Area l a → t.getMem a = s.getMem a) : RootIndex l t := by
  have hJ : ∀ j, j = 2 ∨ j = 3 → ∀ a, AreaJ l j a → t.getMem a = s.getMem a :=
    fun j hj a h => hA a (area_of_J hj h)
  have h1 := hA _ (Or.inl rfl)
  refine ⟨r.left.frame (Or.inl rfl) r2 (hJ 2 (Or.inl rfl)),
    r.right.frame (Or.inr rfl) r3 (hJ 3 (Or.inr rfl)), ?_⟩
  intro nz
  rw [cursor_eq h1] at nz
  obtain ⟨lt, pre, i, post, e, cur⟩ := r.saved nz
  have m2 := Nat.mod_lt (demand s 1) (show 0 < 2 by decide)
  have hsup : 2 + demand s 1 % 2 = 2 ∨ 2 + demand s 1 % 2 = 3 := by omega
  have hpar : 2 + (1 - demand s 1 % 2) = 2 ∨ 2 + (1 - demand s 1 % 2) = 3 := by omega
  have rs : used l s (2 + demand s 1 % 2) ≤ capacity l (2 + demand s 1 % 2) := by
    rcases hsup with h | h <;> rw [h] <;> assumption
  have rp : used l s (2 + (1 - demand s 1 % 2)) ≤ capacity l (2 + (1 - demand s 1 % 2)) := by
    rcases hpar with h | h <;> rw [h] <;> assumption
  rw [demand_eq h1, cursor_eq h1, used_eq (hJ _ hsup), chainIdx_eq (hJ _ hpar) hpar rp,
    label_eq (hJ _ hsup) hsup (by omega)]
  exact ⟨lt, pre, i, post, e, cur⟩

/-- Equal memory keeps the root index. -/
theorem RootIndex.mem (r : RootIndex l s) (r2 : used l s 2 ≤ capacity l 2)
    (r3 : used l s 3 ≤ capacity l 3) (hm : t.mem = s.mem) : RootIndex l t :=
  r.frame r2 r3 (fun a _ => by unfold MachineState.getMem; rw [hm])

#print axioms RootIndex.frame
#print axioms RootIndex.mem

end Alias29.U2752.LogCap.Root
