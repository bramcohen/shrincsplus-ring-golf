import Top2752ScanFill
import Top2752ScanTip

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem big : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem loc18 (b : Word) : TopCombine.loc b 159 = TopSeek.loc (TopCombine.loc b 141) 18 := by
  rw [TopSeek.loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
    BitVec.add_assoc]; rfl

theorem loc99 (b : Word) : TopCombine.loc b 240 = TopSeek.loc (TopCombine.loc b 141) 99 := by
  rw [TopSeek.loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
    BitVec.add_assoc]; rfl

theorem visit_mono {im : Image} {base : Word} {T : Leaves} {S : Shape} {V V' : Nat}
    (h : Visit im base T S V) (hV : V ≤ V') : Visit im base T S V' :=
  fun s st E a b c d e => (h s st E a b c d e).conseq hV (fun _ _ _ h _ => h)

theorem nodup_snoc_iff (L : List FieldTree.Node) (a : FieldTree.Node) :
    (L ++ [a]).Nodup ↔ L.Nodup ∧ a ∉ L := by
  rw [List.nodup_append]; simp
  intro _
  exact ⟨fun h ha => h a ha rfl, fun h b hb e => h (e ▸ hb)⟩

theorem tw_snoc (L : List FieldTree.Node) (a : FieldTree.Node) (B : Bool) :
    (if a ∈ L then (1 : Word) else twinWord (!decide L.Nodup || B)) =
      twinWord (!decide (L ++ [a]).Nodup || B) := by
  have iff := nodup_snoc_iff L a
  by_cases ha : a ∈ L
  · have h : ¬ (L ++ [a]).Nodup := fun h => (iff.1 h).2 ha
    simp [twinWord, ha, h]
  · rw [if_neg ha]
    by_cases hn : L.Nodup
    · have h : (L ++ [a]).Nodup := iff.2 ⟨hn, ha⟩
      simp [hn, h]
    · have h : ¬ (L ++ [a]).Nodup := fun h => hn (iff.1 h).1
      simp [hn, h]

theorem tw_snoc3 (L : List FieldTree.Node) (a : FieldTree.Node) (x y e : Bool) :
    (if a ∈ L then (1 : Word) else twinWord (x || y || (!decide L.Nodup || e))) =
      twinWord (!decide (L ++ [a]).Nodup || x || y || e) := by
  have h := tw_snoc L a (x || y || e)
  have e1 : (x || y || (!decide L.Nodup || e)) = (!decide L.Nodup || (x || y || e)) := by
    cases x <;> cases y <;> cases e <;> cases (decide L.Nodup) <;> rfl
  have e2 : (!decide (L ++ [a]).Nodup || x || y || e) = (!decide (L ++ [a]).Nodup || (x || y || e)) := by
    cases x <;> cases y <;> cases e <;> cases (decide (L ++ [a]).Nodup) <;> rfl
  rw [e1, e2]; exact h

theorem tw_join (n a b e : Bool) : twinWord (n || a || b || e) = twinWord (a || b || (n || e)) := by
  cases n <;> cases a <;> cases b <;> cases e <;> rfl

theorem node_keep {m m' : MachineState} {j c : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
    (h0 : m'.getMem (frameAt j 0) = m.getMem (frameAt j 0))
    (hs : ∀ i < c, ∀ k < 4, m'.getMem (slotAt j i + BitVec.ofNat 64 (8 * k)) =
      m.getMem (slotAt j i + BitVec.ofNat 64 (8 * k)))
    (h : Node m j es lr c) : Node m' j es lr c :=
  ⟨by rw [startOf, half, h0]; exact h.start, by rw [endOf, half, h0]; exact h.finish, h.bound,
    h.small, fun i hi => slot_congr (fun k hk => hs i (lt_of_lt_of_le hi h.bound) k hk) (h.slots i hi)⟩

theorem own_touch {S : Shape} (w : Wf S) {j c : Nat} (hj : 1 ≤ j) (hj' : j < 824)
    (d : j ∉ S.nodes) (hc : c ≤ HT3.Frames.capacity j) {p : Word} (h : Own j c p) : ¬ Touch S p := by
  rintro (b | ⟨i, hi, a⟩)
  · exact (own_area hj' (show 0 < 824 by decide) (by omega) hc h).2 b
  · exact (own_area hj' (wf_nodes S w i hi).2 (fun e => d (e ▸ hi)) hc h).1 a

theorem writes_touch {S : Shape} {j c : Nat} (hj : j ∈ S.nodes) (hc : c ≤ HT3.Frames.capacity j)
    {p : Word} (h : Writes j c p) : Touch S p := by
  rcases h with b | e | ⟨a1, a2⟩
  · exact Or.inl b
  · exact Or.inr ⟨j, hj, Or.inl e⟩
  · exact Or.inr ⟨j, hj, Or.inr (Or.inr ⟨a1, by omega⟩)⟩

theorem writes_foot {S : Shape} (w : Wf S) {j c : Nat} (hj : j < 824) (d : j ∉ S.nodes)
    (hc : c ≤ HT3.Frames.capacity j) {p : Word} (h : Writes j c p) (f : Foot S p) : False := by
  obtain ⟨na, nb⟩ := foot_out hj S w d p f
  rcases h with b | e | ⟨a1, a2⟩
  · exact nb b
  · exact na (Or.inl e)
  · exact na (Or.inr (Or.inr ⟨a1, by have := hc; omega⟩))

theorem writes24 {j c : Nat} (hj : j < 824) :
    ¬ Writes j c (frameAt j 24) := by
  have f := frame_nat hj (show 24 < 64 by decide)
  obtain ⟨L1, -⟩ := big j hj
  rintro (⟨-, b⟩ | e | ⟨a1, -⟩)
  · omega
  · have := congrArg BitVec.toNat e; rw [f, addr_nat' hj] at this; omega
  · omega

theorem fair_cost {a b c d : Nat} (h1 : b ≤ 4 * a + 130 * c) (h2 : c ≤ a) :
    Fair ⟨a, b, c, d⟩ := ⟨h1, h2⟩

/-! ### A join -/

theorem touch_sub {j : Nat} {l r : Shape} {p : Word} :
    (Touch l p ∨ Touch r p ∨ p = frameAt j 24) → Touch (.join j l r) p := by
  rintro (h | h | rfl)
  · rcases h with b | ⟨i, hi, a⟩
    · exact Or.inl b
    · exact Or.inr ⟨i, List.mem_cons_of_mem _ (List.mem_append_left _ hi), a⟩
  · rcases h with b | ⟨i, hi, a⟩
    · exact Or.inl b
    · exact Or.inr ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ hi), a⟩
  · exact Or.inr ⟨j, List.mem_cons_self, Or.inr (Or.inl rfl)⟩

/-- The continuation of a fill uses at most one block. A successful fill
is the only way to insert a new entry at this join. -/
def InsertPrice (es : List Ent) (a : Bool × Half) (y : Bool × St) (c : ExecCost) : Prop :=
  c.blocks ≤ 1 ∧ (y.1 = true → a.1 = true ∧
    ∃ e q, y.2 = .join (es ++ [e]) a.2.l a.2.r a.2.s q)

end Alias29.U2752.Top.Mem
