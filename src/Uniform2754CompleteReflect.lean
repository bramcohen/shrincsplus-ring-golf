import Uniform2754CompleteFirstUse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

/- The first component holds a target and any other draws that are reflected
together. The second is the synthetic carrier. -/
variable {Y : Type} [Fintype Y]

def overwrite (k : Fin 46) (b : Bool) (p : Y × Tape) : Y × Tape :=
  (p.1, Function.update p.2 k b)

def toggle (k : Fin 46) (p : Y × Tape) := overwrite k (!p.2 k) p

omit [Fintype Y] in
theorem toggleInv (k : Fin 46) : Function.Involutive (toggle (Y:=Y) k) := by
  rintro ⟨y,a⟩
  simp [toggle,overwrite]

theorem pair (k : Fin 46) (b : Bool) (F : Y × Tape → ℚ) :
    avg (fun p => F (overwrite k b p)) + avg (fun p => F (overwrite k (!b) p)) =
      2 * avg F := by
  have same : avg F = avg (fun p => F (toggle k p)) :=
    avgCongr (toggleInv k).toPerm F
  have eq (p : Y × Tape) :
      F (overwrite k b p) + F (overwrite k (!b) p) = F p + F (toggle k p) := by
    have h : overwrite k (p.2 k) p = p := by simp [overwrite]
    by_cases e : b=p.2 k
    · rw [e,h];rfl
    have ne : b = !p.2 k := by cases b <;> cases u : p.2 k <;> simp_all
    rw [ne,Bool.not_not,h,add_comm];rfl
  rw [←avgPlus,funext eq,avgPlus,←same,two_mul]

def force (t : ℕ) (b : Bool) : ℕ → Y × Tape → Y × Tape
  | 0, p => p
  | j+1, p => force t b j (overwrite ⟨45-(t+j),by omega⟩ b p)

theorem reflected (F : Y × Tape → ℚ) (nn : ∀ p, 0 ≤ F p)
    (t : ℕ) (b : Bool) (R : Y × Tape → Y × Tape) (inv : Function.Involutive R)
    (symm : ∀ p,F (R p) = F p)
    (swap : ∀ p,R (overwrite ⟨45-t,by omega⟩ b p) =
      overwrite ⟨45-t,by omega⟩ (!b) (R p)) (j : ℕ) :
    avg (fun p => F (force t b j p)) ≤ 2^(j-1) * avg F := by
  induction j with
  | zero => simp [force]
  | succ j ih =>
    let G := fun p => F (force t b j p)
    let k : Fin 46 := ⟨45-(t+j),by omega⟩
    have u := pair k b G
    change avg (fun p => G (overwrite k b p)) ≤ _
    cases j with
    | zero =>
      have e : avg (fun p => G (overwrite k (!b) p)) = avg (fun p => G (overwrite k b p)) := by
        rw [avgCongr inv.toPerm]
        apply congrArg avg
        funext p
        change F (overwrite ⟨45-t,by omega⟩ (!b) (R p)) = F (overwrite ⟨45-t,by omega⟩ b p)
        rw [←swap,symm]
      rw [e] at u
      simp only [Nat.add_sub_cancel,pow_zero,one_mul]
      exact le_of_eq (by rw [←two_mul] at u;exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) u)
    | succ j =>
      have n : 0 ≤ avg (fun p => G (overwrite k (!b) p)) := by
        unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => nn _) (by positivity)
      apply (le_add_of_nonneg_right n).trans
      rw [u,Nat.add_sub_cancel,pow_succ,mul_comm _ (2:ℚ),mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)

def mirror (t : ℕ) (a : Tape) : Tape :=
  fun k => if k.val ≤ 45-t then !a k else a k

theorem mirrorTwice (t : ℕ) : Function.Involutive (mirror t) := by
  intro a
  funext k
  simp only [mirror]
  split <;> simp

theorem mirrorBit {t d : ℕ} (a : Tape) (h : t ≤ d) :
    bitAt (mirror t a) d = !bitAt a d := by
  simp [bitAt,mirror,show 45-d ≤ 45-t by omega]

theorem earlierBit {t d : ℕ} (a : Tape) (h : d < t) (hi : t ≤ 45) :
    bitAt (mirror t a) d = bitAt a d := by
  simp [bitAt,mirror,show ¬ 45-d ≤ 45-t by omega]

def mirrors (t : ℕ) (p : Tape × Tape) := (mirror t p.1,mirror t p.2)

theorem forcedCost (F : Tape × Tape → ℚ) (nn : ∀ p, 0 ≤ F p)
    (t : ℕ) (b : Bool) (symm : ∀ p,F (mirrors t p) = F p) (j : ℕ) :
    avg (fun p => F (force t b j p)) ≤ 2^(j-1) * avg F := by
  apply reflected F nn t b (mirrors t) _ symm
  · intro p
    refine Prod.ext ?_ ?_
    · rfl
    funext k
    by_cases e : k=⟨45-t,by omega⟩
    · subst k
      simp [mirrors,overwrite,mirror]
    simp [mirrors,overwrite,mirror,e]
  rintro ⟨x,y⟩
  exact Prod.ext (mirrorTwice t x) (mirrorTwice t y)

def opposite (x y u v : Site) : Prop :=
  Geometry.same ((x.val:ℤ)+u.val) ((y.val:ℤ)+v.val)

theorem opposite.eq {x y u v : Site} (h : opposite x y u v) : x=y ↔ u=v := by
  unfold opposite Geometry.same at h
  rw [Fin.ext_iff,Fin.ext_iff]
  omega

theorem opposite.next {x y u v : Site} (h : opposite x y u v) (b c : Bool) :
    opposite (step x b) (step y c) (step u (!b)) (step v (!c)) := by
  unfold opposite Geometry.same at h ⊢
  cases b <;> cases c <;> simp [step] <;> omega

theorem opposite.emitEq {x y u v : Site} (h : opposite x y u v) (b c : Bool) :
    emit u (!b) v (!c) = emit x b y c := by
  simp only [emit,←h.eq,←(h.next b c).eq,←(h.next b (!c)).eq,←(h.next (!b) (!c)).eq,
    show ((!b) = !c) ↔ b = c by cases b <;> cases c <;> decide]

theorem mirroredEvent {t d : ℕ} {a' w' : Contacts.Path}
    (base : opposite (a.site t) (w.site t) (a'.site t) (w'.site t))
    (left : ∀ k, t ≤ k → a'.dir k = !a.dir k)
    (right : ∀ k, t ≤ k → w'.dir k = !w.dir k) (lo : t ≤ d) :
    Reentry.event a' w' d = Reentry.event a w d := by
  have atD : opposite (a.site d) (w.site d) (a'.site d) (w'.site d) := by
    induction d, lo using Nat.le_induction with
    | base => exact base
    | succ d le ih =>
      rw [a.follows,w.follows,a'.follows,w'.follows,left _ le,right _ le]
      exact ih.next ..
  rw [Reentry.event,Reentry.event,left _ lo,right _ lo]
  exact atD.emitEq ..


omit [Fintype Y] in
theorem forcedBits (p : Y × Tape) (t j : ℕ) (b : Bool) (stop : t+j ≤ 46) :
    (force t b j p).1=p.1 ∧ ∀ k : Fin 46, (force t b j p).2 k =
      if t ≤ 45-k.val ∧ 45-k.val < t+j then b else p.2 k := by
  induction j generalizing p with
  | zero => exact ⟨rfl,fun k => by rw [if_neg (by omega)];rfl⟩
  | succ j ih =>
    rw [force]
    obtain ⟨e,u⟩ := ih (overwrite ⟨45-(t+j),by omega⟩ b p) (by omega)
    refine ⟨e,fun k => ?_⟩
    rw [u]
    simp only [overwrite,Function.update_apply,Fin.ext_iff]
    split_ifs <;> first | rfl | omega

theorem carrierEvent (t d : ℕ) (lo : t ≤ d) (a w : Tape) (x y : Site) :
    Reentry.event (through (mirror t a) (Coins.backward (mirror t a) t y))
      (through (mirror t w) (Coins.backward (mirror t w) t y)) d =
    Reentry.event (through a (Coins.backward a t x)) (through w (Coins.backward w t x)) d := by
  apply mirroredEvent _ (fun _ h => mirrorBit a h) (fun _ h => mirrorBit w h) lo
  rw [Coins.right,Coins.right,Coins.right,Coins.right]
  rfl

#print axioms forcedBits
#print axioms carrierEvent
#print axioms forcedCost
#print axioms mirroredEvent

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
