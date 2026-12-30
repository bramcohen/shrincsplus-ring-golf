import SourceLate2752
import SourceWideRun2752
import SourceWalkUnion2752

/-! SourceLean2752.md, Pool ordinary walks before stage five. -/
namespace RetainPacked2752.Late
open RetainBatch2752 WideRow Content
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def young (b q : Nat) (s : Config) :=
  youngList s.u b q (mass s (b-1))

def coeff (b q : Nat) (s : Config) := Products.multiplier s.u q b

noncomputable def arrival (b q : Nat) (F : Price) (x : Entry) :=
  value (perColumn 16 b q F) (freshColumns q x)

theorem arrival_eq (b q : Nat) (F : Price) (s : Config)
    (hb : b ≤ 7) (hq : q ≤ 28) :
    value (arrival b q F) (young b q s) =
    value (freshPrice 16 b q F) (young b q s) := by
  apply same_value
  intro x hx
  exact columns_eq 16 b q F x.1.w false false x.1.digits hb hq
    (member_young s.u b q (mass s (b-1)) x hx hq)

theorem splitMerge (b q : Nat) (F : Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (xs : Batch Output) (ys : Batch Entry) :
    value (priceAt F) (jointMerge 16 b q xs ys) =
      value (ordinaryPrice 16 b q F) xs + value (arrival b q F) ys := by
  rw [jointMerge_eq _ _ _ _ hb hq, merged, append_eq, render_eq 16 b q F hb hq,
    append_eq, expand_eq, expand_eq, expand_eq, add_right_comm]
  exact congrArg₂ Nat.add
    (add_value _ _ _ xs (regular_value 16 b q F (by decide) hb hq)) rfl

def entries (b q : Nat) (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let f := fun i => scale (w i * coeff b q (s i)) (young b q (s i))
  f 0 ++ f 1 ++ f 2

def advanceAll (b q : Nat) (w : Fin 3 → Nat) (s : Fin 3 → Config) (xs : Batch Output) :=
  radix stateIndex 27 (jointMerge 16 b q xs (entries b q w s))

def extra (b q : Nat) (F : Price) (s : Config) :=
  coeff b q s * value (freshPrice 16 b q F) (young b q s)

theorem advanceAll_eq (b q : Nat) (w : Fin 3 → Nat) (s : Fin 3 → Config)
    (xs : Batch Output) (F : Price) (hb : b ≤ 7) (hq : q ≤ 28) :
    value (priceAt F) (advanceAll b q w s xs) =
      value (ordinaryPrice 16 b q F) xs +
      (w 0 * extra b q F (s 0) + w 1 * extra b q F (s 1) + w 2 * extra b q F (s 2)) := by
  rw [advanceAll, radix_eq, splitMerge _ _ _ hb hq]
  simp only [entries, append_eq, scale_eq, arrival_eq _ _ _ _ hb hq, extra, Nat.mul_assoc]

theorem stage_eq (b q : Nat) (s : Config) (F : Price) (h : 5 ≤ b) (hb : b ≤ 7)
    (hq : q ≤ 28) (hu : s.u ≤ 64) (hs : s.q = q) :
    value (priceAt F) (jointRun s (b+1)) =
    value (ordinaryPrice 16 b q F) (jointRun s b) + extra b q F s := by
  rw [jointRun, if_neg (show b ≠ 0 by omega), hs, radix_eq, jointMerge_eq _ _ _ _ hb hq,
    merged_scaled _ _ _ _ _ hu hb hq, ordinary_eq _ _ h, fresh_eq _ _ h]
  rfl

#print axioms arrival_eq
#print axioms splitMerge
#print axioms advanceAll_eq
#print axioms stage_eq
end RetainPacked2752.Late
