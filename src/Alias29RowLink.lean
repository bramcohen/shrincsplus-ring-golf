import Alias29Profiles
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H A : Type} [Fintype H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
def fits (j : H) (l : List Atom) :=
  ∀ (t : Quad), (∀ i, t i ≤ cap b + 1) → ∀ g : ℕ → ℕ,
    (∑ a : A, if offer d w (4*b) (fun _ => cap b) j a ≤ t then
      wt j a * g (Contacts.residue d w (4*b) j a) else 0) =
      ∑ i : Fin l.length, ∑ z : Fin (radix b),
      if visits b (l.get i) t ∧ sends b (l.get i) z t then
        (l.get i).copies * g (l.get i).stay else 0
omit [Fintype H] in
theorem row_eq (j : H) (l : List Atom) (e : fits d w b wt j l)
    (base : ℕ) (t : Quad) (ht : ∀ i, t i ≤ cap b + 1) :
    row (offer d w (4*b) (fun _ => cap b))
      (fun j a => ((wt j a * base^Contacts.residue d w (4*b) j a : ℕ):ℚ)) t j =
      (evalList b base t l:ℚ) := by
  rw [eval_as_sum b base t ht,← e t ht (fun i => base^i),row,Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp_all only [if_true, if_false, Nat.cast_zero]

abbrev Groups (k a d : ℕ) := Fin k ⊕ Fin a ⊕ Fin d
def profiles (start boost k a d : ℕ) : Groups k a d → List Atom :=
  Sum.elim (fun _ => aligned 0) (Sum.elim (fun _ => cohort start boost false)
    (fun _ => cohort start boost true))

theorem compatibleProfiles (base start boost k a c : ℕ) (e : H ≃ Groups k a c)
    (h : ∀ j, fits d w b wt j (profiles start boost k a c (e j))) :
    Compatible d w b wt base (productAt b base start boost k a c) := by
  intro t ht
  symm
  refine Eq.trans (Fintype.prod_equiv e _ (fun i => (evalList b base t (profiles start boost k a c i):ℚ))
    (fun j => row_eq d w b wt j _ (h j) base t ht)) ?_
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [profiles,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    productAt,Nat.cast_mul,Nat.cast_pow,mul_assoc]
#print axioms compatibleProfiles
end Short2755.Primary.RootGame.Alias29.Paths
