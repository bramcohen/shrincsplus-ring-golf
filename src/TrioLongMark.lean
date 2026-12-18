import TrioCluster
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
abbrev LongMark (l : ℕ) := Triple × Fin (2^l)
def longMark (g : Gaps) (l : ℕ) (v : Wire) : LongMark l :=
   (triple g v,⟨(extra g v).2.2.2.val % 2^l,Nat.mod_lt _ (by positivity)⟩)
def markValid (g : Gaps) (l : ℕ) := validGap g ∧ l ≤ leftover g
abbrev Spare (g : Gaps) (l : ℕ) :=
   Fin (2^g.1.val) × Fin (2^g.2.1.val) × Fin (2^g.2.2.val) × Fin (2^(leftover g-l))
theorem markCap (g : Gaps) (l : ℕ) (h : markValid g l) :
    Fintype.card (Spare g l) * 2^l = 2^15 := by
  simp only [Spare,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1
  rcases h with ⟨a,b⟩
  unfold validGap latePoint midPoint checkpoints at a
  unfold leftover latePoint midPoint checkpoints at b ⊢
  omega
def spare (g : Gaps) (l : ℕ) (h : markValid g l) (v : Wire) : Spare g l :=
  ((extra g v).1,(extra g v).2.1,(extra g v).2.2.1,⟨(extra g v).2.2.2.val / 2^l,by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [←pow_add,Nat.sub_add_cancel h.2]
    exact (extra g v).2.2.2.isLt⟩)

theorem longInj (g : Gaps) (l : ℕ) (h : markValid g l) (v w : Wire)
    (e : longMark g l v = longMark g l w) (f : spare g l h v = spare g l h w) : v=w := by
  simp only [longMark,Prod.mk.injEq,Fin.mk.injEq] at e
  simp only [spare,Prod.mk.injEq,Fin.mk.injEq] at f
  apply tripleInj g h.1 v w e.1
  refine Prod.ext f.1 (Prod.ext f.2.1 (Prod.ext f.2.2.1 (Fin.ext ?_)))
  exact (Nat.div_add_mod (extra g v).2.2.2.val (2^l)).symm.trans (by rw [f.2.2.2,e.2,Nat.div_add_mod])

theorem longAtom (g : Gaps) (l : ℕ) (h : markValid g l) (j : LongMark l) :
    umean Path (fun v => if longMark g l (wire v)=j then 1 else 0) ≤ 1/2^(33+l) := by
  rw [Trio.Joint.aliasLaw (fun v => if longMark g l v=j then 1 else 0),umean,Fintype.card_fin]
  simp only [sum_boole,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ct : (univ.filter (fun v => longMark g l v=j)).card ≤ Fintype.card (Spare g l) := by
    apply card_le_card_of_injOn (spare g l h) (fun _ _ => mem_univ _)
    intro x hx y hy e
    exact longInj g l h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr ct) (by positivity : (0:ℚ) ≤ 16*2^44)).trans
  have hk := congrArg (fun z : ℕ => (z:ℚ)) (markCap g l h)
  dsimp at hk
  push_cast at hk
  rw [pow_add]
  field_simp
  linarith only [hk]
#print axioms longAtom
end
end Short2755.Primary.TrioCross
