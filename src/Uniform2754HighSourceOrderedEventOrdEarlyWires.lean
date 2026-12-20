import Uniform2754HighSourceOrderedEventOrdEarlyCombine
import Uniform2754HighSourceOrderedEventOrdEarlyCarry

/-! Decode the coordinates needed to recover a witness. A prefix wire
records whether an earlier terminal occurrence has already been used. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain
open _root_.Uniform2754.EarlyReplay
open _root_.Uniform2754.EarlyReplay.Digit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {R : ℕ → Slice} (B : Blocks R)

abbrev Address := ℕ × List Bool

inductive Wire where
  | flag (p : Pin)
  | node (i : ℕ) (path : List Bool)
  | carry (xs : List Address)
  | state (i : ↥days) (j : Fin (B.n i))

def ternary (i : Scan.State) : Digit := if i = 0 then Digit.low else if i = 1 then Digit.mid else Digit.high

theorem ternary_inj : Function.Injective ternary := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ternary] at h ⊢

theorem digit_inj : Function.Injective digit := by
  intro i j h
  cases i <;> cases j <;> simp [digit] at h ⊢

def encode (w : B.Witness) : Option B.Wire → Digit
  | none => Digit.low
  | some (.flag p) => digit (decide (p ∈ w.1))
  | some (.node i p) => digit (Arm.readBit w.2.1 i p)
  | some (.carry xs) => digit (xs.any fun d => Arm.readBit w.2.1 d.1 d.2)
  | some (.state i j) => ternary (w.2.2 i j)

def code (names : ℕ → Option B.Wire) (w : B.Witness) : Env :=
  fun i => B.encode w (names i)

def binary : Option B.Wire → Prop
  | some (.state _ _) => False
  | _ => True

structure Names (l : List Arm) (W : Finset Pin) (a : Expr) (names : ℕ → Option B.Wire) : Prop where
  absent : ∀ i, (∀ t, (i,t) ∉ a.post) → names i = none
  bits : ∀ i, (i,false) ∈ a.post → B.binary (names i)
  flags : ∀ p ∈ W, ∃ j, names j = some (.flag p)
  nodes : ∀ i p, Arm.kept R W l i p → ∃ j, names j = some (.node i p)
  states : ∀ i j, ∃ k, names k = some (.state i j)

variable {B} {l : List Arm} {W : Finset Pin} {a : Expr} {names : ℕ → Option B.Wire}

theorem Names.fits (h : B.Names l W a names) (w : B.Witness) :
    Expr.Fits a.post (B.code names w) := by
  refine ⟨fun i hi => by rw [code,h.absent i hi,encode],?_⟩
  intro i hi
  have hb := h.bits i hi
  have hd (b : Bool) : digit b ≠ Digit.high := by cases b <;> simp [digit]
  unfold code
  cases e : names i with
  | none => simp [encode]
  | some x => cases x <;> simp [e,binary,encode,hd] at hb ⊢

theorem Names.recover (h : B.Names l W a names) (u v : B.Witness)
    (he : B.code names u = B.code names v) :
    (∀ p ∈ W, p ∈ u.1 ↔ p ∈ v.1) ∧ u.2.2 = v.2.2 ∧
      (∀ i p, Arm.kept R W l i p → Arm.readBit u.2.1 i p = Arm.readBit v.2.1 i p) := by
  have hh (j : ℕ) : B.encode u (names j) = B.encode v (names j) := congrFun he j
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj⟩ := h.flags p hp
    have e := hh j
    rw [hj,encode,encode] at e
    simpa using digit_inj e
  · funext i j
    obtain ⟨k,hk⟩ := h.states i j
    have e := hh k
    rw [hk,encode,encode] at e
    exact ternary_inj e
  · intro i p hp
    obtain ⟨j,hj⟩ := h.nodes i p hp
    have e := hh j
    rw [hj,encode,encode] at e
    exact digit_inj e

#print axioms Names.recover
#print axioms Names.fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
