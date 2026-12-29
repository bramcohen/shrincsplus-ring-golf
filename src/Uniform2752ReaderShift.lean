import Uniform2752ReaderPanel
import Uniform2752ReaderExchange
import Uniform2754TransportBottomDriverFair

/-! Exchange on the actual fair reader tape. The schedule may depend
on the first four words. No conditioning on a successful run is needed. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open Alias29.U2752.Coupled
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader (avg avg_const)
open Outer.Joint.ExtMeterB.Seed (Tp)
open Finset
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 550

variable {q : ℕ}

def firstFour (h : 4 ≤ q) (d : Tape q) : Tape 4 :=
  fun i => d ⟨i.val, by omega⟩

def splitTape (h : 4 ≤ q) : Tape q ≃ Tape 4 × Tp (q-4) where
  toFun d := (firstFour h d, suffix d)
  invFun z i := if e : i.val < 4 then z.1 ⟨i.val,e⟩
    else (z.2 ⟨i.val-4, by omega⟩).toFin
  left_inv d := by
    funext i
    dsimp only [firstFour, suffix]
    split
    · rfl
    · exact congrArg d (Fin.ext (by dsimp; omega))
  right_inv z := by
    apply Prod.ext
    · funext i
      simp only [firstFour, dif_pos i.isLt]
    · funext i
      simp only [suffix, dif_neg (show ¬ i.val + 4 < 4 by omega), Nat.add_sub_cancel]

variable (h : 4 ≤ q) {Q : Type} {N : Finset Q}
    (S : Tape 4 → Adaptive (A := BitVec 256) N (q-4))
    (outside : Q → BitVec 256)

/-- The prefix stays fixed in the permutation of free words and suffix. -/
theorem exchange_reader_sum {M : Type} [AddCommMonoid M]
    (G : Tape 4 → (Q → BitVec 256) → M) :
    (∑ w : Cells N → BitVec 256, ∑ d : Tape q,
      G (firstFour h d) (destFull (S (firstFour h d)) (fillFree outside w) (suffix d))) =
    ∑ w : Cells N → BitVec 256, ∑ d : Tape q, G (firstFour h d) (fillFree outside w) := by
  have split (F : Tape 4 → Tp (q-4) → M) :
      (∑ d : Tape q, F (firstFour h d) (suffix d)) =
        ∑ p : Tape 4, ∑ e : Tp (q-4), F p e := by
    rw [← Fintype.sum_prod_type' (f := F)]
    exact (splitTape h).sum_comp (Function.uncurry F)
  calc
    _ = ∑ w : Cells N → BitVec 256, ∑ p : Tape 4, ∑ e : Tp (q-4),
        G p (destFull (S p) (fillFree outside w) e) :=
      sum_congr rfl fun w _ => split (fun p e => G p (destFull (S p) (fillFree outside w) e))
    _ = ∑ w : Cells N → BitVec 256, ∑ p : Tape 4, ∑ _e : Tp (q-4),
        G p (fillFree outside w) := by
      rw [sum_comm, sum_comm (s := (univ : Finset (Cells N → BitVec 256)))]
      exact sum_congr rfl fun p _ => exchange_sum (S p) outside (G p)
    _ = _ := sum_congr rfl fun w _ => (split (fun p _ => G p (fillFree outside w))).symm

theorem exchange_reader (G : (Q → BitVec 256) → ℝ≥0∞) :
    (∑ w : Cells N → BitVec 256, avg (fair q) (fun d =>
      G (destFull (S (firstFour h d)) (fillFree outside w) (suffix d)))) =
    ∑ w : Cells N → BitVec 256, G (fillFree outside w) := by
  have eq := exchange_reader_sum h S outside (fun _ x =>
    G x * ENNReal.ofReal (((Fintype.card (Tape q) : ℚ)⁻¹ : ℚ) : ℝ))
  refine eq.trans (sum_congr rfl fun w _ => ?_)
  exact avg_const (fair q) (G (fillFree outside w))

/-- Avoid comparing the concrete query equality instance with the
classical one used for the abstract free assignment. -/
theorem exchange_on (u : Finset (Cells N → BitVec 256)) (all : ∀ w, w ∈ u)
    (G : (Q → BitVec 256) → ℝ≥0∞) :
    (∑ w ∈ u, avg (fair q) (fun d =>
      G (destFull (S (firstFour h d)) (fillFree outside w) (suffix d)))) =
    ∑ w ∈ u, G (fillFree outside w) := by
  have e : u = univ := Finset.ext fun w => iff_of_true (all w) (mem_univ w)
  rw [e]
  exact exchange_reader h S outside G

open Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf

include h
theorem exchange_schema {sz : Sizes} {K : Type}
    (sv : Schema sz K) (N0 : Finset Query) (t : Raw sz Bool)
    (x : K × Coord → Uniform2754.Menu.Label) (sk : SecretKey)
    (bg : Query → BitVec 256) (G : Hash → ℝ≥0∞) :
    (∑ w : Cells (Nfree N0 sk) → BitVec 256, avg (fair q) (fun d =>
      G (destS sv N0 t x sk (fillFree bg w) (suffix d)))) =
    ∑ w : Cells (Nfree N0 sk) → BitVec 256, G (fillFree bg w) :=
  by
    unfold destS
    exact exchange_on (Q := Query) (N := Nfree N0 sk) h
      (fun _ => sched (n := q-4) sv.service N0 t x sk (uses_schema sv)) bg univ (fun w => mem_univ w) G

/-- Average over exteriors, including the secret and player coins.
The mass of each exterior is per free assignment. -/
theorem exchange_joint {I : Type} [Fintype I] {sz : Sizes} {K : Type}
    (sv : I → Schema sz K) (N0 : I → Finset Query) (t : I → Raw sz Bool)
    (x : I → K × Coord → Uniform2754.Menu.Label) (sk : I → SecretKey)
    (bg : I → Query → BitVec 256) (mass : I → ℝ≥0∞) (G : I → Hash → ℝ≥0∞) :
    (∑ a, mass a * ∑ w : Cells (Nfree (N0 a) (sk a)) → BitVec 256, avg (fair q) (fun d =>
      G a (destS (sv a) (N0 a) (t a) (x a) (sk a) (fillFree (bg a) w) (suffix d)))) =
    ∑ a, mass a * ∑ w : Cells (Nfree (N0 a) (sk a)) → BitVec 256, G a (fillFree (bg a) w) := by
  refine sum_congr rfl fun a _ => ?_
  rw [exchange_schema h]

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
