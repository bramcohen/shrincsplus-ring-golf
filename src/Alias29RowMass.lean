import Alias29RowLink
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H A : Type} [Fintype H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
omit [Fintype H] in
theorem massBound (j : H) (l : List Atom) (h : fits d w b wt j l)
    (hd : ∀ a (i : Fin 4), (d j a).digit (4*b+i.val) ≤ cap b) :
    (∑ a, wt j a) ≤ sumCopies l * radix b := by
  have m := h (fun _ => cap b+1) (fun _ => le_rfl) (fun _ => 1)
  have htop (a : A) : offer d w (4*b) (fun _ => cap b) j a ≤ fun _ => cap b + 1 := by
    intro i
    simp only [offer]
    split
    · exact le_rfl
    split
    · exact Nat.succ_le_succ (hd a i)
    · exact Nat.zero_le _
  simp only [htop,if_true,mul_one] at m
  rw [m]
  have q : sumCopies l = ∑ i : Fin l.length, (l.get i).copies := by
    rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    change _ = ((List.finRange l.length).map (Atom.copies ∘ l.get)).sum
    rw [← List.map_map,List.map_get_finRange]
    rfl
  rw [q,sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum (s:=univ) (g:=fun _ : Fin (radix b) => (l.get i).copies)
    (fun _ _ => by split <;> simp)).trans_eq ?_
  simp [Nat.mul_comm]
theorem safe (k a c : ℕ) (start boost : ℕ) (hs : start ≤ 4) (hb : boost = 0 ∨ boost = 2)
    (x : Groups k a c) : sumCopies (profiles start boost k a c x) ≤ 128 := by
  rcases x with x|x|x
  · exact le_trans (profileLimits.1 0 (by decide)).le (by decide)
  · have e := profileLimits.2.2 start (by omega) false
    rcases hb with rfl|rfl
    · exact e.2.trans (by decide)
    · exact e.1
  · have e := profileLimits.2.2 start (by omega) true
    rcases hb with rfl|rfl
    · exact e.2.trans (by decide)
    · exact e.1
theorem totalBound [DecidableEq H] (start boost k a c : ℕ) (e : H ≃ Groups k a c)
    (h : ∀ j, fits d w b wt j (profiles start boost k a c (e j)))
    (hd : ∀ j z (i : Fin 4), (d j z).digit (4*b+i.val) ≤ cap b)
    (hs : start ≤ 4) (hb : boost = 0 ∨ boost = 2) (ht : k+a+c ≤ 6) :
    (∑ s : H → A, ∏ j, wt j (s j)) ≤ 262144^6 := by
  have n := Fintype.card_congr e
  simp only [Groups,Fintype.card_sum,Fintype.card_fin] at n
  rw [← Fintype.prod_sum (κ:=fun _ => A) wt]
  have lim (j : H) : (∑ x, wt j x) ≤ 262144 :=
    (massBound d w b wt j _ (h j) (hd j)).trans
      (Nat.mul_le_mul (safe k a c start boost hs hb (e j)) (limits b).2)
  refine (prod_le_prod (fun j _ => Nat.zero_le _) (fun j _ => lim j)).trans ?_
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms totalBound
end Short2755.Primary.RootGame.Alias29.Paths
