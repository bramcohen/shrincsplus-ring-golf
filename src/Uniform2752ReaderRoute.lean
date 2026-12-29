import Uniform2752ReaderReadLog
import Uniform2752ReaderBids

/-! A history-only policy for the linked families. Read tests use the
first occurrence in chronological order, including a test of the
earlier prefix at a three-stage relay. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed ReadLog
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] frame

inductive Stage where
  | other
  | tipStart
  | keyStart
  | keyMiddle
  | tipEnd
  | keyEnd

structure Route (sz : Sizes) where
  stage : Query → Stage
  link : Query → BitVec 256 → Query
  tip : List (Entry sz) → Query → Option ℕ
  pk : ℕ
  ordinary : List (Entry sz) → Query → Action

namespace Route
variable {sz : Sizes} (s : Route sz)

def Plain (q : Query) : Prop := frame q = none ∧ q ≠ padding ∧ ¬ Form q

def Before (es : List (Entry sz)) (kind : Stage) (r : Query)
    (test : Query → List (Entry sz) → Prop) : Prop :=
  ∃ q w pre tail, Plain q ∧ s.stage q = kind ∧ s.link q w = r ∧
    es = pre ++ Entry.read q w :: tail ∧ Missing q tail ∧ test q tail

def prior (es : List (Entry sz)) (kind : Stage) (r : Query) :=
  s.Before es kind r (fun _ _ => True)

def triple (es : List (Entry sz)) (r : Query) :=
  s.Before es .keyMiddle r (fun q tail => s.prior tail .keyStart q)

def quote (es : List (Entry sz)) (q : Query) : Action :=
  match s.stage q with
  | .tipStart | .keyStart | .keyMiddle => .save
  | .tipEnd => if s.prior es .tipStart q then .doubleTip (s.tip es q) else .skip
  | .keyEnd => if s.triple es q then .key s.pk else .skip
  | .other =>
    let a := s.ordinary es q
    if a.bid.rate.k ≤ 1 then a else .skip

theorem saved (es : List (Entry sz)) (q : Query)
    (h : s.stage q = .tipStart ∨ s.stage q = .keyStart ∨ s.stage q = .keyMiddle) :
    (s.quote es q).bid.rate.k = 0 := by
  rcases h with h | h | h <;> rw [quote, h] <;> rfl

theorem costs (es : List (Entry sz)) (q : Query) :
    let k := (s.quote es q).bid.rate.k
    k ≤ 1 ∨ (k = 2 ∧ s.prior es .tipStart q) ∨ (k = 3 ∧ s.triple es q) := by
  dsimp only
  unfold quote
  cases h : s.stage q with
  | tipStart | keyStart | keyMiddle => exact Or.inl (Nat.zero_le _)
  | tipEnd =>
    by_cases a : s.prior es .tipStart q
    · exact Or.inr (Or.inl ⟨by rw [if_pos a]; rfl, a⟩)
    · left
      rw [if_neg a]
      exact le_rfl
  | keyEnd =>
    by_cases a : s.triple es q
    · exact Or.inr (Or.inr ⟨by rw [if_pos a]; rfl, a⟩)
    · left
      rw [if_neg a]
      exact le_rfl
  | other =>
    left
    dsimp only
    split
    · assumption
    · exact le_rfl

end Route
end
end Uniform2754.Compiler.Tape.ReaderService
