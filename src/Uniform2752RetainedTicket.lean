import Uniform2752RetainedPhysical
import Alias29ContactsDraw

/-! RetainedContact2752 §§1,7. Adapt the word marginal from
heavy-retained, Uniform2752LargeFirstTicketWord.lean, and the grouping
from Uniform2752LargeFirstAgeBill.lean. All averages are over the
original ticket space and one independent exit bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset FirstCover Contacts PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

def scan (s : ℕ → Bool) (d j : ℕ) : Change :=
  readWord d j (fun a => s (j+1+a.val))

def bit (w : Path) (j t : ℕ) : Bool := decide (w.dir t = w.dir j)

def withExit (w : Path) (j d : ℕ) (exit : Bool) (t : ℕ) :=
  if t = j+1+d then exit else bit w j t

theorem pair_avg {R V : Type} [Fintype R] [Fintype V] (f : R × V → ℚ) :
    avg (fun r => avg (fun v => f (r,v))) = avg f := by
  unfold avg
  rw [← sum_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div]

def toggle {n : ℕ} (a b : Fin n → Bool) := fun i => Bool.xor (a i) (b i)

theorem toggle_invol {n : ℕ} (a : Fin n → Bool) : Function.Involutive (toggle a) := by
  intro b
  funext i
  unfold toggle
  cases a i <;> cases b i <;> rfl

/-- Independent masks act by involutions on the sample space.
Only their action on the observed bits needs to be identified. -/
theorem word_marginal {X : Type} [Fintype X] [Nonempty X] {n : ℕ}
    (read : X → Fin n → Bool) (act : X → (Fin n → Bool) → X)
    (undo : ∀ x m, act (act x m) m = x)
    (moves : ∀ x m, read (act x m) = toggle (read x) m)
    (p : (Fin n → Bool) → ℚ) : avg (fun x => p (read x)) = avg p := by
  have fixed (m : Fin n → Bool) : avg (fun x => p (read (act x m))) =
      avg (fun x => p (read x)) := by
    have inv : Function.Involutive (fun x => act x m) := fun x => undo x m
    exact congrArg (· / (Fintype.card X : ℚ))
      (Equiv.sum_comp inv.toPerm (fun x => p (read x)))
  have inner (x : X) : avg (fun m => p (read (act x m))) = avg p := by
    unfold avg
    simp only [moves]
    exact congrArg (· / (Fintype.card (Fin n → Bool) : ℚ))
      (Equiv.sum_comp (toggle_invol (read x)).toPerm p)
  calc
    _ = avg (fun m => avg (fun x => p (read (act x m)))) := by
      simp_rw [fixed]
      exact (avgConst _).symm
    _ = avg (fun x => avg (fun m => p (read (act x m)))) := by
      unfold avg
      rw [← sum_div,sum_comm,div_right_comm,sum_div]
    _ = _ := by simp_rw [inner]; exact avgConst _

def flipBits (j d : ℕ) (m : Fin (d+1) → Bool) (u : Fin 44 → Bool) (t : Fin 44) :=
  if h : j < t.val ∧ t.val ≤ j+d then
    Bool.xor (u t) (m ⟨t.val-(j+1),by omega⟩)
  else u t

theorem unflip (j d : ℕ) (m : Fin (d+1) → Bool) (u : Fin 44 → Bool) :
    flipBits j d m (flipBits j d m u) = u := by
  funext t
  unfold flipBits
  split <;> simp


def flipTicket (k : Fin 3) (j d : ℕ) (r : Ticket) (m : Fin (d+1) → Bool) :=
  (draw k).symm (((draw k r).1.1,flipBits j d m (draw k r).1.2),(draw k r).2)

theorem draw_flip (k : Fin 3) (j d : ℕ) (r : Ticket) (m : Fin (d+1) → Bool) :
    draw k (flipTicket k j d r m) =
      (((draw k r).1.1,flipBits j d m (draw k r).1.2),(draw k r).2) :=
  (draw k).apply_symm_apply _

def flipPair (k : Fin 3) (j d : ℕ) (x : Ticket × Bool) (m : Fin (d+1) → Bool) :=
  (flipTicket k j d x.1 m,Bool.xor x.2 (m (Fin.last d)))

theorem flip_twice (k : Fin 3) (j d : ℕ) (x : Ticket × Bool) (m : Fin (d+1) → Bool) :
    flipPair k j d (flipPair k j d x m) m = x := by
  apply Prod.ext
  · apply (draw k).injective
    simp only [flipPair,draw_flip,unflip]
  simp [flipPair]

theorem ticket_dir (k : Fin 3) (r : Ticket) (t : ℕ) (h : t < 44) :
    (Event.path k r).dir t = (draw k r).1.2 ⟨t,h⟩ := rfl

def observe (k : Fin 3) (j d : ℕ) (x : Ticket × Bool) (a : Fin (d+1)) :=
  withExit (Event.path k x.1) j d x.2 (j+1+a.val)

theorem moves_word (k : Fin 3) {j d : ℕ} (endpt : j+d < 44)
    (x : Ticket × Bool) (m : Fin (d+1) → Bool) :
    observe k j d (flipPair k j d x m) = toggle (observe k j d x) m := by
  funext a
  by_cases e : a.val = d
  · have ha : a = Fin.last d := Fin.ext e
    subst a
    simp [observe,flipPair,withExit,toggle]
  have h : j+1+a.val < 44 := by omega
  have l : j < 44 := by omega
  have on : j < j+1+a.val ∧ j+1+a.val ≤ j+d := by omega
  have ix : (⟨j+1+a.val-(j+1),by omega⟩ : Fin (d+1)) = a := Fin.ext (by dsimp; omega)
  simp only [toggle,observe,flipPair,withExit,if_neg (show j+1+a.val ≠ j+1+d by omega),
    bit,ticket_dir k _ _ h,ticket_dir k _ _ l,draw_flip,flipBits,dif_pos on,
    dif_neg (show ¬(j < j ∧ j ≤ j+d) by omega),ix]
  cases (draw k x.1).1.2 ⟨j+1+a.val,h⟩ <;> cases (draw k x.1).1.2 ⟨j,l⟩ <;>
    cases m a <;> decide


/-- Average a fixed route's word on the original ticket and an independent
exit bit. No conditioning on the realized route is used. -/
theorem ticket_word (k : Fin 3) {j d : ℕ} (endpt : j+d < 44) (p : Change → ℚ) :
    avg (fun x : Ticket × Bool =>
      p (scan (withExit (Event.path k x.1) j d x.2) d j)) = FirstCover.quote p d j := by
  exact (word_marginal (observe k j d) (flipPair k j d) (flip_twice k j d)
    (moves_word k endpt) (fun m => p (readWord d j m))).trans (word_average p d j)

def exitChange (k : Fin 3) (j : ℕ) (r : Ticket) (a : Fin 6) (e : Bool) :=
  scan (withExit (Event.path k r) j (a.val+1) e) (a.val+1) j

theorem order_avg {X : Type} [Fintype X] {f g : X → ℚ} (le : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (by positivity)

/-- Apply the physical cap once per age. The total evaluated history
price is independent of the directions after summation over histories. -/
theorem age_sum {X : Type} (D : Finset X) (nearTag : X → ℕ) (F : X → Ticket → ℚ)
    (initial : Front) (k : Fin 3) {j : ℕ} (hj : j ≤ 35)
    (price : Ticket → Change → ℚ) (p : Change → ℚ)
    (small : ∀ x ∈ D, nearTag x ≤ 6) (fixed : ∀ r c, price r c = p c)
    (cap : physicalCap D nearTag F initial price (exitChange k j)) :
    ∑ x ∈ D, avg (F x) ≤ mixture initial j p := by
  have maps : ∀ x ∈ D, nearTag x ∈ range 7 :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (small x hx))
  have exchange (d : ℕ) : (∑ x ∈ D with nearTag x = d, avg (F x)) =
      avg (fun r => ∑ x ∈ D with nearTag x = d, F x r) := by
    unfold avg
    rw [← sum_div,sum_comm]
  rw [mixture,Front.mix_eq initial j hj p,← sum_fiberwise_of_maps_to maps,
    ← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  refine add_le_add ?_ (sum_le_sum fun a _ => ?_)
  · rw [exchange]
    refine (order_avg cap.1).trans_eq ?_
    simp_rw [fixed]
    exact avgConst _
  rw [exchange]
  refine (order_avg (cap.2 a)).trans_eq ?_
  simp_rw [fixed]
  have scale (u : ℚ) (g : Ticket → ℚ) : avg (fun r => u * g r) = u * avg g := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]
  rw [scale]
  let f := fun x : Ticket × Bool => p (exitChange k j x.1 a x.2)
  exact congrArg (initial.mass a * ·)
    ((pair_avg f).trans (ticket_word k (j := j) (d := a.val+1) (by omega) p))

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
