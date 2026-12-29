import SignRouteOfferFrame

/-! See docs/reduction/SignLogCapSearch2752.md. A record of level d in
the capped heap links two records of level d-1 at +16 (low and high
halves). Any two linked records of the offer depth give the selected
child trail of the offer, whatever the row: follow the row's bits down. -/
namespace Alias29.U2752.LogCap.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan Signer.Scan.Lower (Cell children chosen sibling bit Pairs)
set_option autoImplicit false

/-- A record of the lists: aligned cell above the callback spill. -/
def Record (A : Word → Prop) (x : Word) : Prop := A x ∧ Cell x ∧ 0xc0000 ≤ x.toNat

/-- `Linked A s d x`: x is a record of level d all of whose descendants are
records of `A`, linked through the child words at +16. -/
def Linked (A : Word → Prop) (s : MachineState) : Nat → Word → Prop
  | 0, x => Record A x
  | d+1, x => Record A x ∧ Linked A s d (children s x).1 ∧ Linked A s d (children s x).2

theorem Linked.record {A : Word → Prop} {s : MachineState} :
    ∀ {d x}, Linked A s d x → Record A x
  | 0, _, h => h
  | _+1, _, h => h.1

/-- The links survive any change that keeps the child words of `A`. -/
theorem Linked.transfer {A : Word → Prop} {s t : MachineState}
    (keep : ∀ x, A x → t.getMem (x+16) = s.getMem (x+16)) :
    ∀ {d x}, Linked A s d x → Linked A t d x
  | 0, _, h => h
  | d+1, x, h => by
    have same : children t x = children s x := by
      unfold children
      rw [keep x h.1.1]
    refine ⟨h.1, ?_, ?_⟩ <;> rw [same]
    · exact Linked.transfer keep h.2.1
    · exact Linked.transfer keep h.2.2

theorem Linked.mono {A B : Word → Prop} {s : MachineState} (sub : ∀ x, A x → B x) :
    ∀ {d x}, Linked A s d x → Linked B s d x
  | 0, _, h => ⟨sub _ h.1, h.2⟩
  | _+1, _, h => ⟨⟨sub _ h.1.1, h.1.2⟩, Linked.mono sub h.2.1, Linked.mono sub h.2.2⟩

/-- Pick one of a pair by the row's bit at level j. -/
def side (l : Lower.Layer) (r j : Nat) (q : Word × Word) : Word :=
  if bit l r j = 0 then q.1 else q.2

def other (l : Lower.Layer) (r j : Nat) (q : Word × Word) : Word :=
  if bit l r j = 0 then q.2 else q.1

/-- The pairs met going down from the top pair, k levels below the top. -/
def down (l : Lower.Layer) (r D : Nat) (s : MachineState) (top : Word × Word) : Nat → Word × Word
  | 0 => top
  | k+1 => children s (side l r (D-k) (down l r D s top k))

/-- Indexed by level: level j is D-j steps below the top. -/
def path (l : Lower.Layer) (r D : Nat) (s : MachineState) (top : Word × Word) : Pairs :=
  fun j => down l r D s top (D-j)

theorem down_linked {A : Word → Prop} {s : MachineState} {l : Lower.Layer} {r D : Nat}
    {top : Word × Word} (ha : Linked A s D top.1) (hb : Linked A s D top.2) :
    ∀ k, k ≤ D → Linked A s (D-k) (down l r D s top k).1 ∧
      Linked A s (D-k) (down l r D s top k).2
  | 0, _ => ⟨ha, hb⟩
  | k+1, hk => by
    obtain ⟨h1, h2⟩ := down_linked ha hb k (by omega)
    have pick : Linked A s (D-k) (side l r (D-k) (down l r D s top k)) := by
      unfold side; split
      · exact h1
      · exact h2
    show Linked A s (D-(k+1)) (children s (side l r (D-k) (down l r D s top k))).1 ∧
      Linked A s (D-(k+1)) (children s (side l r (D-k) (down l r D s top k))).2
    generalize side l r (D-k) (down l r D s top k) = x at pick ⊢
    obtain ⟨m, hm⟩ : ∃ m, D-k = m+1 := ⟨D-k-1, by omega⟩
    rw [hm] at pick
    rw [show D-(k+1) = m by omega]
    exact ⟨pick.2.1, pick.2.2⟩

theorem path_linked {A : Word → Prop} {s : MachineState} {l : Lower.Layer} {r D : Nat}
    {top : Word × Word} (ha : Linked A s D top.1) (hb : Linked A s D top.2) (j : Nat)
    (hj : j ≤ D) :
    Linked A s j (path l r D s top j).1 ∧ Linked A s j (path l r D s top j).2 := by
  have h := down_linked (l := l) (r := r) ha hb (D-j) (by omega)
  rw [show D-(D-j) = j by omega] at h
  exact h

theorem chosen_eq (l : Lower.Layer) (r j : Nat) (p : Pairs) : chosen l r j p = side l r j (p j) := rfl
theorem sibling_eq (l : Lower.Layer) (r j : Nat) (p : Pairs) : sibling l r j p = other l r j (p j) := rfl

theorem path_top (l : Lower.Layer) (r D : Nat) (s : MachineState) (top : Word × Word) :
    path l r D s top D = top := by
  show down l r D s top (D-D) = _
  rw [Nat.sub_self]; rfl

theorem path_next (l : Lower.Layer) (r D : Nat) (s : MachineState) (top : Word × Word)
    (j : Nat) (hj : j < D) :
    children s (side l r (j+1) (path l r D s top (j+1))) = path l r D s top j := by
  show children s (side l r (j+1) (down l r D s top (D-(j+1)))) = down l r D s top (D-j)
  obtain ⟨k, hk⟩ : ∃ k, D-(j+1) = k := ⟨_, rfl⟩
  rw [hk, show D-j = k+1 by omega]
  show _ = children s (side l r (D-k) (down l r D s top k))
  rw [show D-k = j+1 by omega]

theorem sides {A : Word → Prop} {s : MachineState} {l : Lower.Layer} {r D : Nat}
    {top : Word × Word} (ha : Linked A s D top.1) (hb : Linked A s D top.2) (j : Nat)
    (hj : j ≤ D) :
    Record A (side l r j (path l r D s top j)) ∧ Record A (other l r j (path l r D s top j)) := by
  obtain ⟨h1, h2⟩ := path_linked (l := l) (r := r) (top := top) ha hb j hj
  unfold side other
  split
  · exact ⟨h1.record, h2.record⟩
  · exact ⟨h2.record, h1.record⟩

/-- Two linked records at the offer depth give the selected trail. -/
theorem trail {A : Word → Prop} {s : MachineState} {l : Lower.Layer} {r : Nat}
    {a b : Word} (ha : Linked A s (Lower.depth l r) a) (hb : Linked A s (Lower.depth l r) b) :
    ∃ pairs : Pairs, pairs (Lower.depth l r) = (a, b) ∧ Lower.Trail l r pairs s ∧
      ∀ i, i < Lower.depth l r → 0xc0000 ≤ (chosen l r (i+1) pairs).toNat := by
  have ha' : Linked A s (Lower.depth l r) (a, b).1 := ha
  have hb' : Linked A s (Lower.depth l r) (a, b).2 := hb
  refine ⟨path l r (Lower.depth l r) s (a, b), path_top _ _ _ _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j hj; rw [chosen_eq]; exact (sides ha' hb' j hj).1.2.1
  · intro j hj; rw [sibling_eq]; exact (sides ha' hb' j hj).2.2.1
  · intro j hj; rw [chosen_eq]; exact path_next _ _ _ _ _ j hj
  · intro i hi; rw [chosen_eq]; exact (sides ha' hb' (i+1) hi).1.2.2

open Attached.Route in
/-- The offer's `Trail` from the registers and two linked records. -/
theorem offer {A : Word → Prop} {s : MachineState} {p : Uniform2752.Digest.Place}
    {l : Attached.Layer}
    (ha : Linked A s (depth p l) (s.getReg .x17)) (hb : Linked A s (depth p l) (s.getReg .x18)) :
    ∃ pairs, LowerCall.Trail p l pairs s := by
  obtain ⟨pairs, top, tr, lists⟩ :=
    trail (l := Attached.lower l) (r := row p l) ha hb
  have e : depth p l = Lower.depth (Attached.lower l) (row p l) := rfl
  exact ⟨pairs, ⟨by rw [e, top], by rw [e, top], tr, lists⟩⟩

#print axioms Linked.transfer
#print axioms trail
#print axioms offer
end Alias29.U2752.LogCap.Tree
