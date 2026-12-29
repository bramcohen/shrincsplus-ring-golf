import Uniform2752InteriorBandEnds
import Uniform2752InteriorBandMatrix

/-! Decidable shape checks for the inputs of one band, and the lemmas that
they discharge `Bands.Boundary.Ends`.

* `mixOk`: at the first-date block every flag has at least `width (10 - b)`
  mixing rows (`MixRows`).
* `initialOk`: the initial vector has length 29 and the exact binomial
  weights (`Initial`).
* `termOk`: a terminal vector has at least `width 11` entries and no marked
  mass at counts up to 12 (`Terminal.length`, `Terminal.marked`).
* `fullOk v row`: the natural row `row` is at most the scaled terminal vector
  at counts up to 12. With a guard bounded by the row this gives
  `Terminal.full`.

* `srcOk`: the matrix inputs of every flag: the freed bit is a single bit or
  zero and differs from the required bit; core and tail rows have an entering
  count below the number of rows and a tag below 2, tail rows an exit count at
  most `l`; flag keys and local keys are distinct.

Each check is a `Bool` that `decide +kernel` evaluates on a band's inputs. -/

namespace Uniform2752InteriorBandShape
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Uniform2752InteriorBandMatrix
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Boundary

/-- The mixing-row check for the blocks from index `n` on. -/
def mixOkFrom : Nat → List BlockIn → Bool
  | _, [] => true
  | n, B :: Bs =>
    (!B.first || B.flags.all (fun fi => decide (width (10 - n) ≤ fi.mix.length))) &&
      mixOkFrom (n + 1) Bs

def mixOk (blocks : List BlockIn) : Bool := mixOkFrom 0 blocks

theorem mixOkFrom_spec (Bs : List BlockIn) : ∀ (n : Nat), mixOkFrom n Bs = true →
    ∀ b, ∀ B ∈ Bs[b]?, B.first = true → ∀ fi ∈ B.flags, width (10 - (n + b)) ≤ fi.mix.length := by
  induction Bs with
  | nil => intro n _ b B hB; simp at hB
  | cons B0 Bs ih =>
    intro n h b B hB first fi hf
    simp only [mixOkFrom, Bool.and_eq_true] at h
    cases b with
    | zero =>
      have e : B0 = B := by simpa using hB
      subst e
      have h1 := h.1
      simp only [first, Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at h1
      simpa using h1 fi hf
    | succ b =>
      have hB' : B ∈ Bs[b]? := by simpa using hB
      have := ih (n + 1) h.2 b B hB' first fi hf
      have e : n + 1 + b = n + (b + 1) := by omega
      rwa [e] at this

theorem mixOk_spec {blocks : List BlockIn} (h : mixOk blocks = true) : MixRows blocks := by
  intro b B hB first fi hf
  simpa using mixOkFrom_spec blocks 0 h b B hB first fi hf

def initialOk (u q : Nat) (initial : List Nat) : Bool :=
  initial.length == 29 && (List.range 29).all fun c => initial.getD c 0 == binomial u q c

theorem initialOk_spec {u q : Nat} {initial : List Nat} (h : initialOk u q initial = true) :
    Initial u q initial := by
  simp only [initialOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun c hc => h.2 c (by omega)⟩

theorem qat_qvec (v : Vec) (i : Nat) :
    qat (qvec v) i = (((v.getD i (0, 0)).1 : ℚ), ((v.getD i (0, 0)).2 : ℚ)) := by
  simp only [qat, qvec, List.getD, List.getElem?_map]
  cases v[i]? <;> rfl

def termOk (v : Vec) : Bool :=
  decide (width 11 ≤ v.length) && (List.range 13).all fun c => (v.getD (index 11 c) (0, 0)).2 == 0

def fullOk (v : Vec) (row : List Nat) : Bool :=
  (List.range 13).all fun c => decide (row.getD c 0 ≤ 16 ^ (c - 4) * (v.getD (index 11 c) (0, 0)).1)

theorem centers_eleven : centers 11 = 4 := by simp [centers]

theorem terminal_of {v : Vec} {row : List Nat} {guard : ℕ → ℚ} (ht : termOk v = true)
    (hf : fullOk v row = true) (hg : ∀ c ≤ 12, guard c * 2 ^ 200 ≤ (row.getD c 0 : ℚ)) :
    Terminal v guard := by
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at ht
  simp only [fullOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hf
  refine ⟨ht.1, fun c hc => ?_, fun c hc => ?_⟩
  · have hr := hf c (by omega)
    rw [qat_qvec, scale, centers_eleven]
    refine (hg c hc).trans ?_
    have hq : ((row.getD c 0 : ℕ) : ℚ) ≤ ((16 ^ (c - 4) * (v.getD (index 11 c) (0, 0)).1 : ℕ) : ℚ) :=
      Nat.cast_le.mpr hr
    simpa using hq
  · rw [qat_qvec]
    have h2 := ht.2 c (by omega)
    simp only [h2, Nat.cast_zero]

/-- The band inputs satisfy `Ends` when the four checks pass and the guards are
bounded by the rows. -/
theorem ends_of {u q : Nat} {p : Inputs} {guard : ℕ → ℕ → ℚ} {row0 row4 : List Nat}
    (hb : p.blocks.length = 11) (hm : mixOk p.blocks = true)
    (hi : initialOk u q p.initial = true)
    (h0 : termOk p.T0 = true) (h4 : termOk p.T4 = true)
    (f0 : fullOk p.T0 row0 = true) (f4 : fullOk p.T4 row4 = true)
    (g0 : ∀ c ≤ 12, guard 0 c * 2 ^ 200 ≤ (row0.getD c 0 : ℚ))
    (g4 : ∀ c ≤ 12, guard 4 c * 2 ^ 200 ≤ (row4.getD c 0 : ℚ)) :
    Ends u q p guard :=
  ⟨hb, mixOk_spec hm, initialOk_spec hi, terminal_of h0 f0 g0, terminal_of h4 f4 g4⟩

/-- The number of rows of a block matrix. -/
def nrows (M : MatIn) : Nat := M.k + if M.book0 then 0 else 1

/-- The invariants of one matrix input that `split` and `matrix` rely on. -/
def matOk (M : MatIn) : Bool :=
  [0, 1, 2, 4, 8].contains M.free && (required M &&& M.free == 0) &&
    M.core.all (fun r => decide (r.1 < nrows M) && decide (r.2.2.1 < 2)) &&
    M.tail.all (fun r => decide (r.1 < nrows M) && decide (r.2.1 ≤ M.l) && decide (r.2.2.1 < 2))

def flagOk (F : FlagSrc) : Bool :=
  matOk F.plain && F.locals.all (fun p => matOk p.2) && decide (F.locals.map (·.1)).Nodup

def srcOk (blocks : List BlockSrc) : Bool :=
  blocks.all fun B => B.flags.all flagOk && decide (B.flags.map (·.f)).Nodup

end Uniform2752InteriorBandShape
