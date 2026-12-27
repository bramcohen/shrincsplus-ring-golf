import SignHeadSources

/-! Statement and proofs; built by the lead before landing.

The three handoffs of the lower trees reveal 22, 21 and 22 marks at `0x70678`, `0x70888` and
`0x70a80`, the packing fields 69 to 90, 91 to 111 and 112 to 133. Later handoffs and the header
frames leave an earlier group untouched, so at the owner search the fields hold exactly the
revealed records. The bounds of the revealed values transfer to the fields 69 to 133 of
`Earlier`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open HT3 (low high value)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

open OwnerFinish (capacity)

/-- The packing field of the first record of each group. -/
def fieldOf : Layer → Nat
  | .ht0 => 69
  | .ht1 => 91
  | .ht2 => 112

theorem triple_of_written {t : MachineState} {i : Nat} {v : Reveal.Record}
    (w : Reveal.Written t (0x70000+24*i) v) :
    PackValue.triple t.mem i = OwnerCodec.bytes v := by
  have read : PackValue.triple t.mem i =
      t.getMem (PackValue.addr i + 16) ++
        (t.getMem (PackValue.addr i + 8) ++ t.getMem (PackValue.addr i)) := rfl
  rw [read]
  rw [show PackValue.addr i+16 = Reveal.atN (0x70000+24*i+16) from Reveal.plus _ 16,
    show PackValue.addr i+8 = Reveal.atN (0x70000+24*i+8) from Reveal.plus _ 8,
    show PackValue.addr i = Reveal.atN (0x70000+24*i) from rfl,w.1,w.2.1,w.2.2]
  rfl

/-- The memory words in `[lo, hi)` are the same in the two states. -/
def MarksSame (s t : MachineState) (lo hi : Nat) : Prop :=
  ∀ x : Word, lo ≤ x.toNat → x.toNat < hi → t.getMem x = s.getMem x

theorem MarksSame.trans {s t u : MachineState} {lo hi : Nat} (a : MarksSame s t lo hi)
    (b : MarksSame t u lo hi) : MarksSame s u lo hi :=
  fun x h1 h2 => (b x h1 h2).trans (a x h1 h2)

theorem written_transport {s t : MachineState} {p : Nat} {v : Reveal.Record}
    (hp : p + 24 ≤ 0x70c90) (k : MarksSame s t p (p + 24)) (w : Reveal.Written s p v) :
    Reveal.Written t p v := by
  obtain ⟨a, b, c⟩ := w
  have n0 : (Reveal.atN p).toNat = p := Reveal.atN_nat (by omega)
  have n8 : (Reveal.atN (p+8)).toNat = p + 8 := Reveal.atN_nat (by omega)
  have n16 : (Reveal.atN (p+16)).toNat = p + 16 := Reveal.atN_nat (by omega)
  exact ⟨(k _ (by omega) (by omega)).trans a, (k _ (by omega) (by omega)).trans b,
    (k _ (by omega) (by omega)).trans c⟩

/-- The mark region of one group. -/
def GroupKept (l : Layer) (s t : MachineState) : Prop :=
  MarksSame s t (markBase l) (markBase l + 24 * count l)

theorem GroupKept.trans {l : Layer} {s t u : MachineState} (a : GroupKept l s t)
    (b : GroupKept l t u) : GroupKept l s u := MarksSame.trans a b

theorem headKept {l : Layer} {s t : MachineState} (f : HeadFrame s t) : GroupKept l s t := by
  intro x h1 h2
  have mb := mark_bounds l
  apply f
  right
  constructor <;> omega

private theorem slots_big (l : Layer) :
    ∀ y ∈ [Lower.carrySlot (lower l), Lower.carrySlot (lower l) + 8, (0x18f0 : Word),
      Lower.nonceSlot (lower l), (0x1908 : Word)],
      0x70c90 ≤ y.toNat ∨ y.toNat < 0x70678 := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  cases l
  · have c : Lower.carrySlot (lower .ht2) = 0x70d50 := rfl
    have n : Lower.nonceSlot (lower .ht2) = 0x70cc0 := rfl
    rw [c, n] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide)
  · have c : Lower.carrySlot (lower .ht1) = 0x70d38 := rfl
    have n : Lower.nonceSlot (lower .ht1) = 0x70ca8 := rfl
    rw [c, n] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide)
  · have c : Lower.carrySlot (lower .ht0) = 0x70d20 := rfl
    have n : Lower.nonceSlot (lower .ht0) = 0x70c90 := rfl
    rw [c, n] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide)

theorem handKept {l l' : Layer} {r k : Nat} {ps : Lower.Pairs} {s t : MachineState}
    (h : Handoff l' r k ps s t) (hne : l ≠ l') : GroupKept l s t := by
  intro x h1 h2
  have mb := mark_bounds l
  have slots := slots_big l'
  apply h.frame
  refine ⟨⟨.inl (by omega), ?_⟩, ?_, ?_⟩
  · intro hmem
    have := slots x hmem
    omega
  · intro e
    have e1 : x.toNat = (0x18f8 : Word).toNat := congrArg BitVec.toNat e
    have e2 : (0x18f8 : Word).toNat = 0x18f8 := rfl
    omega
  · cases l <;> cases l' <;> simp only [markBase, count] at h1 h2 ⊢ <;>
      first | omega | exact absurd rfl hne

private theorem group_written {l : Layer} {j : Nat} (hj : j < count l) {s t : MachineState}
    (g : GroupKept l s t) {v : Reveal.Record}
    (w : Reveal.Written s (markBase l + 24 * j) v) : Reveal.Written t (markBase l + 24 * j) v := by
  have mb := mark_bounds l
  refine written_transport (by omega) ?_ w
  intro x h1 h2
  exact g x (by omega) (by omega)

variable {old d s entry : MachineState} {p : Place} {pr : Prior p d s}
  {a : BitVec 256} {n b : Nat} {q : Hash}

/-- The revealed record of each group is still in memory at the owner search. -/
theorem marks_final (w : HeadTrail pr) (l : Layer) {j : Nat} (hj : j < count l) :
    Reveal.Written s (markBase l + 24 * j) (markValue l (pr.first (lower l)) j) := by
  cases l
  · -- ht2: written at call1, kept through the ht1 and ht0 handoffs and the header frames
    have e : pr.first (lower .ht2) = pr.two.first := rfl
    rw [e]
    exact group_written hj
      ((((headKept w.one.before).trans (handKept w.one.after (by intro h; cases h))).trans
        (headKept w.zero.before)).trans
        ((handKept w.zero.after (by intro h; cases h)).trans (headKept w.tail)))
      (w.two.after.marks j hj)
  · -- ht1: written at call0
    have e : pr.first (lower .ht1) = pr.one.first := rfl
    rw [e]
    exact group_written hj
      (((headKept w.zero.before).trans (handKept w.zero.after (by intro h; cases h))).trans
        (headKept w.tail))
      (w.one.after.marks j hj)
  · -- ht0: written at ring
    have e : pr.first (lower .ht0) = pr.zero.first := rfl
    rw [e]
    exact group_written hj (headKept w.tail) (w.zero.after.marks j hj)

theorem triple_mark (w : HeadTrail pr) (l : Layer) {j : Nat} (hj : j < count l) :
    PackValue.triple s.mem (fieldOf l + j) =
      OwnerCodec.bytes (markValue l (pr.first (lower l)) j) := by
  apply triple_of_written
  rw [show 0x70000 + 24 * (fieldOf l + j) = markBase l + 24 * j by
    cases l <;> simp only [fieldOf, markBase] <;> omega]
  exact marks_final w l hj

/-- The bounds of the revealed values give the fields 69 to 133 of `Earlier`. -/
theorem marks_bound (w : HeadTrail pr) (k : Fin 4)
    (src : ∀ l, ∀ j, j < count l →
      (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat < capacity k (fieldOf l + j))
    (i : Nat) (h1 : 69 ≤ i) (h2 : i < 134) :
    (PackValue.triple s.mem i).toNat < capacity k i := by
  by_cases a0 : i < 91
  · have e : i = fieldOf .ht0 + (i - 69) := by simp only [fieldOf]; omega
    rw [e, triple_mark w .ht0 (by simp only [count]; omega)]
    exact src .ht0 (i - 69) (by simp only [count]; omega)
  by_cases a1 : i < 112
  · have e : i = fieldOf .ht1 + (i - 91) := by simp only [fieldOf]; omega
    rw [e, triple_mark w .ht1 (by simp only [count]; omega)]
    exact src .ht1 (i - 91) (by simp only [count]; omega)
  · have e : i = fieldOf .ht2 + (i - 112) := by simp only [fieldOf]; omega
    rw [e, triple_mark w .ht2 (by simp only [count]; omega)]
    exact src .ht2 (i - 112) (by simp only [count]; omega)

#print axioms triple_of_written
#print axioms handKept
#print axioms marks_final
#print axioms marks_bound
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
