import Uniform2754SmallDueTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}
abbrev EndQuote := ℕ → ℕ → ℚ

def orientedEnd (g : H → Status) (u : ℕ) (l m : Mask) (p : Pick H) (V : EndQuote) (x : Bits 4) :=
  base g u 7 (stencil 7 x) l
    (fun r z => avg (fun t => Masks.ind (matchesMask 7 m r z t)) * V (tagOf l r) (stays r)) p /
    (radix 7:ℚ)^Fintype.card H

def endTicket (u k : ℕ) (n : Bool → ℕ) (l m : Mask) (V : EndQuote) :=
  resolve l (fun v a => ticketPrice u 7 k n l v m (V a))

theorem endTicketEq (h : FullFits 7 g w) (hp : weight g u 7 p ≠ 0) (l m : Mask) (V : EndQuote) :
    avg (orientedEnd g u l m p V) = endTicket u w.k (load p) l m V := by
  have n := liveLoad h hp
  have lim : populationSize (clip w).k (load p) ≤ Fintype.card (Fin q) := by
    simp only [populationSize,clip,Fintype.card_fin]
    omega
  let Y (x : Bits 4) (v : Bool) (a : ℕ) := normalizedPrice l (stencil 7 x) v m (V a) g u 7 p
  refine Eq.trans (b:=avg fun x => resolve l (Y x)) ?_ ?_
  · apply congrArg avg
    funext x
    exact (congrArg (· / (radix 7:ℚ)^Fintype.card (Fin q)) (peel g u 7 (stencil 7 x) l p
      (fun a y z => avg (fun t => Masks.ind (matchesMask 7 m y z t)) * V a (stays y)))).trans
      (resolveDiv _ _ _)
  rw [resolveAvg]
  apply congrArg (resolve l)
  funext v a
  simp_rw [Y,shortPrice _ _ _ _ _ hp (clipped h) lim]
  exact ticketEq u 7 w.k (load p) l v m (V a)
#print axioms endTicketEq
end

section
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}
variable {C : RowCost (Fin q)} {l m : Mask} {V : EndQuote}

def CoversEnd (u k : ℕ) (C : RowCost H) (g : H → Status) (p : Pick H) (l m : Mask) (V : EndQuote) :=
  ∀ x : Bits 4, ∀ a : Labeling l H, ∀ y : Choices g u 7 (stencil 7 x) (role a),
    p = pickBand g (picked y) →
    count g (picked y) < k+l.card*2 →
    lastKept u k C m g (picked y) ≤ V (tagOf l (picked y)) (stays (picked y))

theorem majorize (x : Bits 4) (nn : ∀ i j, 0 ≤ V i j)
    (pay : CoversEnd u k C g p l m V) :
    max 0 (quoted u k C g l m x p) ≤ orientedEnd g u l m p V x := by
  unfold quoted orientedEnd base
  apply max_le
  · apply div_nonneg _ (by positivity)
    refine sum_nonneg fun a _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
    dsimp only
    split
    · refine mul_nonneg (prod_nonneg fun j _ => ?_) (mul_nonneg (nonnegAvg _) (nn _ _))
      unfold basePrice;split <;> positivity
    exact le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  dsimp only
  split
  · rename_i e
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => ?_)
    · unfold History2754Arrival.kept
      split
      · rename_i t
        exact mul_le_mul_of_nonneg_left (pay x a y e t) (nonnegAvg _)
      exact mul_nonneg (nonnegAvg _) (nn _ _)
    unfold basePrice;split <;> positivity
  exact le_rfl
#print axioms majorize
end

variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}

def billEnd (u c : ℕ) (n : Bool → ℕ) (d : Fin 4) (i first : Bool) (V : Mask → EndQuote) :=
  ∑ m ∈ selected d i first,endTicket u c n (Partial.due i d m) m (V m)

theorem totalEnd {C : RowCost (Fin q)} {d : Fin 4} {i first : Bool} {V : Mask → EndQuote}
    (h : FullFits 7 g w) (hp : weight g u 7 p ≠ 0)
    (nn : ∀ m ∈ selected d i first, ∀ a s, 0 ≤ V m a s)
    (pay : ∀ m ∈ selected d i first,CoversEnd u k C g p (Partial.due i d m) m (V m)) :
    terminalPanel u k d C i first g p ≤ billEnd u w.k (load p) d i first V := by
  let A (x : Bits 4) (m : Mask) := orientedEnd g u (Partial.due i d m) m p (V m) x
  refine le_trans (b:=avg fun x => ∑ m ∈ selected d i first,A x m) ?_ ?_
  · apply avgMono
    intro x
    apply max_le
    · exact sum_nonneg fun m hm => (le_max_left ..).trans (majorize x (nn m hm) (pay m hm))
    exact sum_le_sum fun m hm => (le_max_right ..).trans (majorize x (nn m hm) (pay m hm))
  apply le_of_eq
  unfold billEnd
  simp_rw [←endTicketEq h hp]
  unfold avg
  rw [sum_comm,sum_div]
#print axioms totalEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
