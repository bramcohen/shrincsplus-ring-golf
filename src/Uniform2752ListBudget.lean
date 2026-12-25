import Uniform2752JoinTails
import Uniform2752Reduced
open ShrincsGolfCandidate.Match
namespace Uniform2752.Reuse
open Uniform2752.CountScreen
open Uniform2753.CountScreen (missFraction)
open Uniform2753.CountScreen.Rates
open Uniform2752.Residues Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Cost of the join at depth `d` of lower tree `i` on limbs of width `l` (2,753: a hand-written
table of 24 tuples, here read off `Uniform2752.JoinTails.widths/moduli`). -/
def localRate (l : ℕ) (i : Fin 3) (d : Fin 8) : ℝ :=
  Uniform2752.Residues.Failed l ((Uniform2752.JoinTails.moduli i).get d)
    ((Uniform2752.JoinTails.widths i).get d.succ) ((Uniform2752.JoinTails.widths i).get d.castSucc)
    (Uniform2752.Residues.modulus_pos' i d)

theorem localBound (l : ℕ) (hl : l = 119 ∨ l = 120) (i : Fin 3) (d : Fin 8) :
    localRate l i d ≤ 4093 / 2^(Uniform2752.JoinTails.exponent i + 12) :=
  Uniform2752.Residues.reduced_pair (l := l) (hl := hl) (i := i) (d := d)

variable {Ω ι : Type} [Fintype Ω]

/-- A lower tree as at most 255 charged joins plus a limb-clash event. The list `list` has the root
width `(widths i).get 0 = (data (i+1)).offers` of `Uniform2752.JoinTails.root_offers`. -/
structure Lists (i : Fin 3) (Ω ι : Type) [Fintype Ω] where
  width : Fin 255 → ℕ
  width_ok : ∀ a, width a = 119 ∨ width a = 120
  depth : Fin 255 → Fin 8
  short : Fin 255 → Ω → Prop
  charge : ∀ a, pr (short a) ≤ localRate (width a) i (depth a)
  clash : Ω → Prop
  collision : pr clash ≤ 1/2^86
  list : Ω → List ι
  full : ∀ o, ¬clash o → (∀ a, ¬short a o) →
    (list o).Nodup ∧ (list o).length = (Uniform2752.JoinTails.widths i).get 0

variable {i : Fin 3}

def Lists.bad (s : Lists i Ω ι) (o : Ω) : Prop := (∃ a ∈ univ, s.short a o) ∨ s.clash o

theorem Lists.bill (s : Lists i Ω ι) : pr s.bad ≤ (loss (i.val+1) : ℝ) := by
  have u := pr_exists univ s.short (4093 / 2^(Uniform2752.JoinTails.exponent i + 12))
    (fun a _ => (s.charge a).trans (localBound _ (s.width_ok a) i _))
  refine (pr_or _ _).trans ((add_le_add u s.collision).trans ?_)
  rw [card_univ, Fintype.card_fin]
  fin_cases i <;> norm_num [Uniform2752.JoinTails.exponent, loss]

/-- The numeric search bound of `Uniform2752.JoinTails.Cover.search_le`, for any event whose
probability is at most the loss of level `i + 1`. -/
theorem search_le_of_loss (P : ℝ) (h : P ≤ (loss (i.val + 1) : ℝ)) {c : ℕ}
    (hc : c < newCT (i.val + 1)) :
    let l := i.val + 1
    let ok := selectedDraws (layer l) (newCT l) c
    P + (missFraction (range (2^144)) ok ((Uniform2752.JoinTails.widths i).get 0) : ℝ) +
      (missFraction (allDraws (layer l) (newCT l) c) ok 14 : ℝ) ≤
        (((data l).share / 10000 : ℚ) / 2 ^ bits l : ℚ) := by
  dsimp only
  rw [Uniform2752.JoinTails.root_offers]
  refine (add_le_add_left (add_le_add_left h _) _).trans ?_
  have step := Rat.cast_le (K := ℝ) |>.mpr (search_bound (by omega) hc)
  rw [Rat.cast_add, Rat.cast_add] at step
  exact step

theorem Lists.search_le (s : Lists i Ω ι) {c : ℕ} (hc : c < newCT (i.val + 1)) :
    let l := i.val + 1
    let ok := selectedDraws (layer l) (newCT l) c
    pr s.bad + (missFraction (range (2^144)) ok ((Uniform2752.JoinTails.widths i).get 0) : ℝ) +
      (missFraction (allDraws (layer l) (newCT l) c) ok 14 : ℝ) ≤
        (((data l).share / 10000 : ℚ) / 2 ^ bits l : ℚ) :=
  search_le_of_loss (pr s.bad) s.bill hc

#print axioms localBound
#print axioms Lists.bill
#print axioms search_le_of_loss
#print axioms Lists.search_le
end
end Uniform2752.Reuse
