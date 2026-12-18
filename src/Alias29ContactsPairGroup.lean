import Alias29ContactsPairVacancy
import Alias29ContactsPairDigits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ)

def side (i : Fin 4) := decide (2 ≤ i.val)
def hue (y : ↥m × Bool) := side y.1.val

theorem stripeReserved : ∀ (i : Fin 4) (o a : Bool), ∀ r ∈ Choice.reserved i.val o a,
    band .pending r = some (side i) := by decide

theorem validOff (h : weight g u b p ≠ 0) (j : H) (l : (g j).live=true) : p j=none := by
  cases e : p j
  · rfl
  apply False.elim;apply h
  apply prod_eq_zero (mem_univ j)
  simp [e,sideRate,l]

theorem singleOff {s : Status} (h : s.live≠true) (o : Option Bool) (r : Role) :
    single u b f r s o v t X = single u b f r .pending o v t X := by
  cases s with
  | centered => contradiction
  | pending => rfl
  | released a i rad mark =>
    cases r with
    | none => rfl
    | some x => rcases x with ⟨k,w⟩; rfl

theorem badStripe (s : Status) (a : Option Bool) (i : Fin 4) (o : Bool) (h : a ≠ some (side i)) :
    single u b f (some (i,o)) s a v t X = 0 := by
  by_cases l : s.live=true
  · apply sum_eq_zero; intro k _;have y := k.isLt;simp [offers,l] at y
  rw [singleOff f v t X l]
  apply sum_eq_zero
  intro k _
  have e := List.get_mem (offers .pending u b f (some (i,o))) k
  generalize (offers .pending u b f (some (i,o))).get k = r at *
  simp only [offers,Status.live,Bool.false_eq_true,false_or] at e
  split at e
  · contradiction
  have eq := stripeReserved i o (f i) r e
  simp [slice,raw,eq,h]

theorem uncolored (e : Labeling m H) (h : ¬colored (hue (m:=m)) p e) :
    (∏ j, single u b f (role e j) (g j) (p j) v t X) = 0 := by
  unfold colored at h
  push Not at h
  obtain ⟨y,hy⟩ := h
  apply prod_eq_zero (mem_univ (e y))
  rw [roleAt]
  exact badStripe f v t X _ _ _ _ hy

theorem absentSize (p : Pick H) :
    absent p = Fintype.card H - load p false - load p true := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun j => p j=some false)
  have k := card_filter_add_card_filter_not (s:=univ.filter fun j => p j ≠some false)
    (fun j => p j=some true)
  rw [filter_filter,filter_filter] at k
  have a : univ.filter (fun j => p j ≠some false ∧ p j=some true) = univ.filter (fun j => p j=some true) := by
    ext j;simp only [mem_filter,mem_univ,true_and];cases p j with
    | none => simp
    | some x => cases x <;> simp
  have b : univ.filter (fun j => p j ≠some false ∧ ¬p j=some true) = univ.filter (fun j => p j=none) := by
    ext j;simp only [mem_filter,mem_univ,true_and];cases p j with
    | none => simp
    | some x => cases x <;> simp
  rw [a,b] at k
  rw [card_univ] at h
  unfold absent load
  rw [←h,←k];omega
#print axioms uncolored
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
