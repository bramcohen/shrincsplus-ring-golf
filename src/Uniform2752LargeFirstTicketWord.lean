import Uniform2752LargeFirstPaidRoutes
import Uniform2752LargeFirstTargetColumn

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame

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
  rw [Refresh.swap_average (fun z : X × (Fin n → Bool) => (act z.1 z.2,z.2))
    (by rintro ⟨x,m⟩; exact Prod.ext (undo x m) rfl)]
  have inner (x : X) : avg (fun m => p (read (act x m))) = avg p := by
    unfold avg
    simp only [moves]
    exact congrArg (· / (Fintype.card (Fin n → Bool) : ℚ))
      (Equiv.sum_comp (toggle_invol (read x)).toPerm p)
  change avg (fun x => avg (fun m => p (read (act x m)))) = avg p
  simp_rw [inner]
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

def flipBits (j d : ℕ) (m : Fin (d+1) → Bool) (u : Fin 44 → Bool) (t : Fin 44) :=
  if h : j < t.val ∧ t.val ≤ j+d then
    Bool.xor (u t) (m ⟨t.val-(j+1),by omega⟩)
  else u t

theorem unflip (j d : ℕ) (m : Fin (d+1) → Bool) (u : Fin 44 → Bool) :
    flipBits j d m (flipBits j d m u) = u := by
  funext t
  unfold flipBits
  split <;> simp

end BoundaryFrame
namespace BoundaryFrame
open Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)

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

end BoundaryFrame
namespace BoundaryFrame
open Contacts Paths Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)

/-- Average a fixed route's word on the original ticket and an independent
exit bit. No conditioning on the realized route is used. -/
theorem ticket_word (k : Fin 3) {j d : ℕ} (endpt : j+d < 44) (p : Change → ℚ) :
    avg (fun x : Ticket × Bool =>
      p (scan (withExit (Event.path k x.1) j d x.2) d j)) = quote p d j := by
  exact (word_marginal (observe k j d) (flipPair k j d) (flip_twice k j d)
    (moves_word k endpt) (fun m => p (readWord d j m))).trans (word_average p d j)

theorem selected_mean (k : Fin 3) {j : ℕ} (early : j < 36)
    (p : Change → ℚ) {xs : List Arc} (e : Enumerated xs) :
    avg (fun x : Ticket × Bool =>
      p (selectedChange (Event.path k x.1) j xs x.2)) = nearPrice p xs j := by
  by_cases zero : nearTag xs = 0
  · simp only [nearPrice,selectedChange,if_pos zero]
    rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  simp only [nearPrice,selectedChange,if_neg zero]
  have := near_limit e
  exact ticket_word k (by omega) p

end BoundaryFrame
#print axioms BoundaryFrame.word_marginal
#print axioms BoundaryFrame.moves_word
#print axioms BoundaryFrame.ticket_word
#print axioms BoundaryFrame.selected_mean
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
