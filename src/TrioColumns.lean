import TrioTarget
import RootFitsPayload
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

abbrev Index := Fin 14
abbrev Column (i : Fin 31) := Fin (load i) → Word
abbrev Curve := ℕ → ℚ
def action (o : Option Knot) (g : Curve) (j : ℕ) : ℚ :=
  match o with
  | none => 0
  | some k => k.t*rho^k.j * g (min 242 (j+k.j)) +
      (1-k.t)*rho^(k.j+1) * g (min 242 (j+(k.j+1)))

def fixed {A : Type} (pick : Index → A → Option Knot) (last : Curve) (R : Index → A) :
    List Index → Curve
  | [] => last
  | s::l => action (pick s (R s)) (fixed pick last R l)

def avg {A : Type} [Fintype A] (pick : Index → A → Option Knot) (last : Curve) :
    List Index → Curve
  | [] => last
  | s::l => fun j => umean A (fun a => action (pick s a) (avg pick last l) j)

variable {A : Type} (pick : Index → A → Option Knot) (last : Curve)
theorem scope (R T : Index → A) (l : List Index) (h : ∀ s ∈ l, R s = T s) :
    fixed pick last R l = fixed pick last T l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [fixed,fixed,h s (by simp),ih (fun t ht => h t (by simp [ht]))]

variable [Fintype A] [Nonempty A]
theorem resample (s : Index) (l : List Index) (hs : s ∉ l) (j : ℕ) :
    umean (Index → A) (fun R => fixed pick last R (s::l) j) =
    umean A (fun a => umean (Index → A) (fun R => action (pick s a) (fixed pick last R l) j)) := by
  let e := Terminal.swap (A:=A) (fun t : Index => t=s)
  let F := fun y : (Index → A) × (Index → A) => fixed pick last y.1 (s::l) j
  have h : umean _ F = umean _ (fun y => F (e y)) := by
    unfold umean; rw [Equiv.sum_comp]
  have ex : (fun y => F (e y)) =
      fun y => action (pick s (y.2 s)) (fixed pick last y.1 l) j := by
    funext y
    unfold F
    rw [fixed,scope pick last (e y).1 y.1 l (by
      intro t ht
      exact if_neg (show t≠s by rintro rfl; contradiction))]
    rw [show (e y).1 s = y.2 s from if_pos rfl]
  rw [ex,umean_prod,umean_prod] at h
  simp only [F,umean_const] at h
  rw [h,commute (fun (r t : Index → A) => action (pick s (t s)) (fixed pick last r l) j)]
  exact RootGame.FitsCert.one (fun _ => A) s (fun a => umean (Index → A)
    (fun r => action (pick s a) (fixed pick last r l) j))

theorem columnDP (l : List Index) (nd : l.Nodup) (j : ℕ) :
    umean (Index → A) (fun R => fixed pick last R l j) = avg pick last l j := by
  induction l generalizing j with
  | nil => exact umean_const _ _
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := List.nodup_cons.mp nd
    rw [resample pick last s l hs,avg]
    apply umean_congr
    intro a
    cases e : pick s a with
    | none => exact umean_const _ _
    | some k => simp only [action,umean_add,umean_mul_left,ih hl]
#print axioms columnDP
end
end Short2755.Primary.Trio
