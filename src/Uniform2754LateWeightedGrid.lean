import Uniform2754LateWeightedStamp
import Uniform2754LateWeightedTags

/-! Separate the continuation into the row tariff, the inactive lane
factor, and a table indexed by the four remaining state variables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank
structure Tariff where
  C : ℚ
  U : ℚ
  H : ℚ
  Z : ℚ

structure Grid where
  L : ℚ
  V : ℕ → Bool → ℕ → Bool → ℚ

structure Tariff.Good (A : Tariff) : Prop where
  c : 0 ≤ A.C
  u : 1 ≤ A.U
  h : 1 ≤ A.H
  z : 1 ≤ A.Z

structure Grid.Good (D : Grid) : Prop where
  l : 1 ≤ D.L
  v : ∀ k p d f, 0 ≤ D.V k p d f

def value (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) (d : ℕ) :=
  A.C * tags r A.H A.Z s.flags * entry r t s A.U D.L *
    D.V s.center s.pending d (seen r t s)

def common (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) :=
  A.C * tags r A.H A.Z s.flags * stamp r t s A.U D.L

def child (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (k d : ℕ) (f : Bool)
    (n : ℕ) (p extra fresh : Bool) (a : Check) :=
  let on := setNow r t k extra fresh
  let next := if t%4 = 3 then 0 else streak d k n a
  let flag := if t%4 = 3 then false else f || on
  ratio (t/4) d k (t == r.last) a * blockFee t (t == r.last) *
    updateFee r A.H A.Z t f on * D.V n p next flag

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t : ℕ} {w : Move}

theorem ticket_nn (ok : A.Good) (i : ℕ) : 0 ≤ ticket r A.H A.Z i := by
  have := ok.h
  have := ok.z
  unfold ticket
  split <;> split <;> try split
  all_goals linarith

theorem tags_nn (ok : A.Good) (flags : ℕ) : 0 ≤ tags r A.H A.Z flags := by
  have hh (i : ℕ) : 0 ≤ if flags.testBit i then ticket r A.H A.Z i else 1 := by
    split
    · exact ticket_nn ok _
    · exact zero_le_one
  exact mul_nonneg (mul_nonneg (mul_nonneg (hh 0) (hh 1)) (hh 2)) (hh 3)

theorem value_nn (ok : A.Good) (gd : D.Good) (d : ℕ) : 0 ≤ value A r t D s d := by
  have hu := ok.u
  have hl := gd.l
  exact mul_nonneg (mul_nonneg (mul_nonneg ok.c (tags_nn ok _))
    (by unfold entry; split <;> positivity)) (gd.v _ _ _ _)

theorem common_nn (ok : A.Good) (gd : D.Good) : 0 ≤ common A r t D s := by
  have hu := ok.u
  have hl := gd.l
  exact mul_nonneg (mul_nonneg ok.c (tags_nn ok _)) (by unfold stamp; split <;> positivity)

theorem child_nn (ok : A.Good) (gd : D.Good) (k d : ℕ) (f : Bool)
    (n : ℕ) (p extra fresh : Bool) (a : Check) : 0 ≤ child A r t D k d f n p extra fresh a := by
  refine mul_nonneg (mul_nonneg ?_ ?_) (gd.v _ _ _ _)
  · unfold ratio blockFee
    split <;> positivity
  · unfold updateFee
    split
    · exact ticket_nn ok _
    · exact zero_le_one

#print axioms child_nn
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
