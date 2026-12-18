import Alias29CommonWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option exponentiation.threshold 4000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b : ℕ} (o : Overlay b g)
def monoLetter (z : Stage) (c : Option Bool) :=
  if c=none then 1 else Frame.token place (place^29) z (c == some true)
theorem monoWeight (f : Frame g) :
    (∏ j, monoLetter (g j) (f.val j)) = place^addr f := by
  rw [addr,pow_add,pow_mul,←Frame.powers]
  rw [←prod_subset (s₁:=f.active) (s₂:=univ) (subset_univ _) (by
    intro j _ hj
    have a : f.val j = none := by simpa [Frame.active] using hj
    simp [monoLetter,a]),prod_subtype _ (fun j => Iff.rfl)]
  refine prod_congr ?_ ?_
  · congr 1
  intro j _
  rw [monoLetter,if_neg (mem_filter.mp j.property).2]
  rfl
theorem monoSum (j : H) :
    (∑ z ∈ Frame.alphabet (g j), monoLetter (g j) z) =
      Frame.cell (univ \ centers g) (Integer.pair 1) j := by
  cases e : (g j).live <;>
    simp [Frame.alphabet,e,monoLetter,Frame.token,Frame.cell,centers,Integer.pair,Integer.R,place]
theorem monoPack :
    pack place (fun _ : Frame g => 1) addr = Integer.pair 1 ^ (Fintype.card H-(centers g).card) := by
  have e := Frame.prodCell (univ \ centers g) (Integer.pair 1)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at e
  rw [←e]
  simp_rw [←monoSum]
  rw [prod_univ_sum,sum_subtype _ (fun q => Frame.alphabetIff q),pack]
  exact sum_congr rfl fun f _ => by rw [one_mul,monoWeight]
include o in
theorem monoAt (hq : Fintype.card H ≤ 28) (a c : ℕ) (ha : a < 29) (hc : c < 29) :
    Integer.coef (Integer.pair 1^(Fintype.card H-o.count.k)) a c =
      atDegree (fun _ : Frame g => 1) addr (a+29*c) := by
  change Integer.coef (Integer.pair 1^(Fintype.card H-(centers g).card)) a c = _
  rw [←readCoef,←monoPack]
  refine recover _ _ _ 841 ?_ ?_ _ (by omega)
  · intro f
    have := f.totalCard o
    have hn := card_le_univ f.active
    unfold addr; omega
  simp only [sum_const,card_univ,smul_eq_mul,mul_one]
  refine (Fintype.card_subtype_le _).trans_lt ?_
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
  exact (Nat.pow_le_pow_right (by decide) hq).trans_lt (by decide +kernel)
#print axioms monoAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
