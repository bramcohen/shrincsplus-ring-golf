import Uniform2752PlayerPathPay

/-! The player path on the real walk: §4.2 of
`docs/reduction/Uniform2754WorkerThreePlayerPath.md` for the destination `real pg sk h p t`.

The destination is `real pg sk h p t`: the honest hash `h`, the real signer at `sk`, and
releases by `p.offer`.  The serviced history is the run of `p.machine t`, and its snapshots
are `states x p t n`, as in `revisedExt`.  Neither `p` nor `t` sees `sk`.

* `first_diff`: either the two walks agree through step `n`, or there is a first step `i < n`
  where they agree up to `i` and the step from the common state differs.
* `diff_ask`: at an ask that step is a **first read** (`cached q es = none`), because the
  real walk's cache holds `h` (`cache_true`).  A done step never differs.
* `Gen sk q`: `q` is a secret-address form whose candidate is the matching half of `sk`
  (α for salt reads, σ for coefficient and bottom reads).
* `gen_list`: a differing genuine ask puts the matching half on the service's candidate
  lists `la`/`lh`, i.e. the event `I` of `pay`.
* `incl_real`: for any win `w` with values in `[0,1]`,
  `w (real …) ≤ 1_{RAsk ∨ RSign} + 1_I + w (service run)`.
  Here `RAsk` (a first differing read at a non-genuine address) and `RSign` (a first differing
  sign or grant step) are the comparison cases outside the reader: R of (4).
* `pay_real`: the averaged form over `Ω × Fin 2^128 × Fin 2^128`, with `sk = α + 2^128 σ`.
  The service, tree and view are functions of `ω` alone; this is input (ii), now a matter of
  types.  The service-side bound `w (service run) ≤ 1_{R₀} + U + 1_B` remains a named input:
  the reader's own bill, (iii).
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)


variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

abbrev Run := (p.machine t).run x

theorem step_free (t' : Raw sz Bool) (z : RunState sz (K × Coord)) :
    (p.machine t).step x z = (p.machine t').step x z := rfl

/-- The step of the two walks from a common state differs. -/
def Diff (z : RunState sz (K × Coord)) : Prop := follow pg sk h p z ≠ (p.machine t).step x z

theorem first_diff (n : ℕ) :
    real pg sk h p t n = Run p t x n ∨
      ∃ i < n, real pg sk h p t i = Run p t x i ∧ Diff pg sk h p t x (Run p t x i) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rcases ih with e | ⟨i, hi, ei, di⟩
    · by_cases d : Diff pg sk h p t x (Run p t x n)
      · exact .inr ⟨n, by omega, e, d⟩
      · left
        unfold Diff at d
        have d2 := not_not.mp d
        unfold real
        rw [walk_step]
        change follow pg sk h p (real pg sk h p t n) = (p.machine t).step x (Run p t x n)
        rw [e, d2]
    · exact .inr ⟨i, by omega, ei, di⟩

theorem diff_done {a : Bool} {es : History sz} {rel : K × Coord → Bool} :
    ¬ Diff pg sk h p t x ((Raw.done a, es), rel) := by
  intro d
  exact d rfl

theorem diff_ask {i : ℕ} {q : Query} {k : BitVec 256 → Raw sz Bool} {es : History sz}
    {rel : K × Coord → Bool} (e : real pg sk h p t i = ((Raw.ask q k, es), rel))
    (d : Diff pg sk h p t x ((Raw.ask q k, es), rel)) : cached q es = none := by
  cases hc : cached q es with
  | none => rfl
  | some v =>
    exfalso
    have ct := cache_true pg sk h p t i q v (by rw [e]; exact hc)
    subst ct
    apply d
    change ((k (h q), .read q (h q) :: es), _) =
      (((cached q es).getD _ |> k, .read q ((cached q es).getD _) :: es), _)
    rw [hc]
    rfl

/-- `q` is a secret-address form whose candidate is the matching half of `sk`. -/
def Gen (q : Query) : Prop :=
  (Salt q ∧ candA q = sk.toNat % 2^128) ∨
    (¬ Salt q ∧ (Coef q ∨ Bottom q) ∧ candS q = sk.toNat / 2^128)

theorem gen_list {n i : ℕ} (hi : i < n) {q : Query} {k : BitVec 256 → Raw sz Bool}
    {es : History sz} {rel : K × Coord → Bool}
    (e : Run p t x i = ((Raw.ask q k, es), rel)) (c : cached q es = none) (g : Gen sk q) :
    sk.toNat % 2^128 ∈ la (states x p t n) ∨ sk.toNat / 2^128 ∈ lh (states x p t n) := by
  have st : states x p t n ⟨i, hi⟩ = some ((Raw.ask q k, es), rel) := by
    unfold states
    change observe (Run p t x i) = _
    rw [e]
    rfl
  rcases g with ⟨sa, ca⟩ | ⟨ns, f, cs⟩
  · left
    unfold la
    refine List.mem_map.mpr ⟨⟨i, hi⟩, ?_, ?_⟩
    · rw [Finset.mem_toList]
      unfold stepsA
      rw [mem_filter, st]
      exact ⟨mem_univ _, ⟨Or.inl sa, c⟩, sa⟩
    · rw [st]
      exact ca
  · right
    unfold lh
    refine List.mem_map.mpr ⟨⟨i, hi⟩, ?_, ?_⟩
    · rw [Finset.mem_toList]
      unfold stepsS
      rw [mem_filter, st]
      exact ⟨mem_univ _, ⟨Or.inr f, c⟩, ns⟩
    · rw [st]
      exact cs

/-- A first differing read at an address that is not genuine. -/
def RAsk (n : ℕ) : Prop :=
  ∃ i < n, real pg sk h p t i = Run p t x i ∧ Diff pg sk h p t x (Run p t x i) ∧
    ∃ q k es rel, Run p t x i = ((Raw.ask q k, es), rel) ∧ ¬ Gen sk q

/-- A first differing sign step. -/
def RSign (n : ℕ) : Prop :=
  ∃ i < n, real pg sk h p t i = Run p t x i ∧ Diff pg sk h p t x (Run p t x i) ∧
    ∃ m k es rel, Run p t x i = ((Raw.sign m k, es), rel)

def IGen (n : ℕ) : Prop :=
  sk.toNat % 2^128 ∈ la (states x p t n) ∨ sk.toNat / 2^128 ∈ lh (states x p t n)

theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

theorem ind_one {P : Prop} (hp : P) : ind P = 1 := by unfold ind; rw [if_pos hp]

/-- (i) on the real walk. -/
theorem incl_real (n : ℕ) (w : RunState sz (K × Coord) → ℚ) (w0 : ∀ z, 0 ≤ w z)
    (w1 : ∀ z, w z ≤ 1) :
    w (real pg sk h p t n) ≤ ind (RAsk pg sk h p t x n ∨ RSign pg sk h p t x n) +
      ind (IGen sk p t x n) + w (Run p t x n) := by
  have a := ind_nn (RAsk pg sk h p t x n ∨ RSign pg sk h p t x n)
  have b := ind_nn (IGen sk p t x n)
  rcases first_diff pg sk h p t x n with e | ⟨i, hi, ei, di⟩
  · rw [e]; linarith
  have big : (RAsk pg sk h p t x n ∨ RSign pg sk h p t x n) ∨ IGen sk p t x n := by
    have ei0 := ei
    have di0 := di
    rcases hz : Run p t x i with ⟨⟨s, es⟩, rel⟩
    rw [hz] at ei di
    cases s with
    | done a => exact absurd di (diff_done pg sk h p t x)
    | ask q k =>
      have c := diff_ask pg sk h p t x ei di
      by_cases g : Gen sk q
      · exact .inr (gen_list sk p t x hi hz c g)
      · exact .inl (.inl ⟨i, hi, ei0, di0, q, k, es, rel, hz, g⟩)
    | sign m k => exact .inl (.inr ⟨i, hi, ei0, di0, m, k, es, rel, hz⟩)
  have wr := w1 (real pg sk h p t n)
  have wn := w0 (Run p t x n)
  rcases big with r | g
  · rw [ind_one r]; linarith
  · rw [ind_one g]; linarith

/-! ### Averaged over the two halves -/

/-- The key with low half `a` and high half `s`. -/
def key (a s : Fin (2^128)) : SecretKey := BitVec.ofNat 256 (a.val + 2^128 * s.val)

theorem key_toNat (a s : Fin (2^128)) : (key a s).toNat = a.val + 2^128 * s.val := by
  unfold key
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := a.isLt
  have := s.isLt
  omega

theorem key_lo (a s : Fin (2^128)) : (key a s).toNat % 2^128 = a.val := by
  rw [key_toNat]
  have := a.isLt
  omega

theorem key_hi (a s : Fin (2^128)) : (key a s).toNat / 2^128 = s.val := by
  rw [key_toNat]
  have := a.isLt
  omega

/-- (4) on the real walk: the service, tree and view depend on `ω` only; the destination
hash may depend on everything.  `svc` is the reader's own bill on the service run. -/
theorem pay_real {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Ω → Programs sz)
    (hh : Ω → Fin (2^128) → Fin (2^128) → Hash) (pp : Ω → Service sz (K × Coord))
    (tt : Ω → Raw sz Bool) (xx : Ω → K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (w0 : ∀ z, 0 ≤ w z) (w1 : ∀ z, w z ≤ 1)
    (U : Ω → Fin (2^128) → Fin (2^128) → ℚ) (U0 : ∀ ω a s, 0 ≤ U ω a s)
    (R0 B : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (svc : ∀ ω a s, w (Run (pp ω) (tt ω) (xx ω) n) ≤ ind (R0 ω a s) + U ω a s + ind (B ω a s)) :
    let W := fun ω a s => w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
    let R := fun ω a s => R0 ω a s ∨
      RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
      RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
    (∑ ω, ∑ a, ∑ s, W ω a s) ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) +
        (2^128 : ℕ) * ∑ ω, (J (states (xx ω) (pp ω) (tt ω) n) : ℚ) := by
  intro W R
  apply pay (2^128) (fun ω => states (xx ω) (pp ω) (tt ω) n) W U R B
  intro ω a s
  have i := incl_real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n w w0 w1
  have v := svc ω a s
  have e : IGen (key a s) (pp ω) (tt ω) (xx ω) n ↔
      (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨ s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n)) := by
    unfold IGen
    rw [key_lo, key_hi]
  have hI : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) =
      ind (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨ s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n)) := by
    unfold ind
    by_cases hg : IGen (key a s) (pp ω) (tt ω) (xx ω) n
    · rw [if_pos hg, if_pos (e.mp hg)]
    · rw [if_neg hg, if_neg (fun h => hg (e.mpr h))]
  rw [hI] at i
  have nB := ind_nn (B ω a s)
  have nI := ind_nn (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨
    s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n))
  have u := U0 ω a s
  by_cases r : R ω a s
  · rw [ind_one r]
    have := w1 (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
    show w _ ≤ _
    linarith
  · have r0 : ¬ R0 ω a s := fun h => r (.inl h)
    have r1 : ¬ (RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
        RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n) := fun h => r (.inr h)
    have z0 : ind (R0 ω a s) = 0 := by unfold ind; rw [if_neg r0]
    have z1 : ind (RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
        RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n) = 0 := by
      unfold ind; rw [if_neg r1]
    have zr : ind (R ω a s) = 0 := by unfold ind; rw [if_neg r]
    rw [z0] at v
    rw [z1] at i
    rw [zr]
    show w _ ≤ _
    linarith

#print axioms first_diff
#print axioms diff_ask
#print axioms gen_list
#print axioms incl_real
#print axioms pay_real
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
