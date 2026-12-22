import Uniform2754LateProductAxis
import Uniform2754LateProductRun

namespace Uniform2754.LateProduct.Axis
open Digits
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000

theorem read_advance {p : Options} {m v i : ℕ} (hp : p.fits)
    (hv : Small v) (hi : i < m) :
    Digits.get base (advance p m v) i =
      (score p (Digits.get base v i) (Digits.get base v (i+1)) 0 + (unit-1)) / unit := by
  let e := v >>> (768*1)
  let l := 0
  have he : Small e := small_shift hv 1
  have hl : Small l := by intro j; simp [l,Digits.get,limit]
  let good := fun x => ∀ j < m, Digits.get base x j < 2^767
  have lin {q : Linear} (hq : q.fits) : good (q.apply v e l) := by
    intro j _
    rw [read_linear hq hv he hl]
    exact linear_bound hq (hv j) (he j) (hl j)
  have mx {x y : ℕ} (hx : good x) (hy : good y) : good (selectMax m x y) := by
    intro j hj
    rw [read_max hj hx hy]
    exact max_lt (hx j hj) (hy j hj)
  obtain ⟨hf,hx,hy,hz⟩ := hp
  have a := mx (lin hf) (lin hx)
  have b := mx (lin hy) (lin hz)
  unfold advance
  dsimp only
  rw [read_round hi (mx a b),read_max hi a b,read_max hi (lin hf) (lin hx),
    read_max hi (lin hy) (lin hz),read_linear hf hv he hl,read_linear hx hv he hl,
    read_linear hy hv he hl,read_linear hz hv he hl]
  unfold e
  rw [read_shift,show Digits.get base l i = 0 by simp [l,Digits.get]]
  rfl

theorem rows_of_check {p : Rates} {d x u b : ℕ} {r : Ratios} {f : Table}
    (hp : Adequate p r u b) (hc : fieldsOK p.plain d x = true)
    (hi : Under d f (scaled (line x))) :
    Rows (ordinary r u b) d f (fun t => scaled (row p d x t)) := by
  refine ⟨hi,?_⟩
  intro j hj s hs e l hel
  obtain ⟨q,hq,hcov⟩ := hp.plain s hs
  refine (single_le hcov (row p d x j) e l).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  by_cases hl : l = 0
  · subst l
    have bound : e < d+1 := by omega
    have ok : Small (walk p.plain (d+1) x j) := by
      have g := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
      have h : fields (d+1) (walk p.plain (d+1) x j) =
          walk p.plain (d+1) x j := eq_of_beq g
      exact h ▸ fields_small (d+1) (walk p.plain (d+1) x j)
    simp only [row,single,line,if_true,Nat.zero_add,one_ne_zero,if_false]
    rw [walk.eq_2,read_advance hp.fits ok bound]
    exact Nat.div_le_div_right (Nat.add_le_add_right (score_le hq _ _ _) _)
  simp [row,single,line,hl,Linear.apply,ceilRatio,Digits.unit]

theorem ends_of_check {p : Rates} {d x u b : ℕ} {r : Ratios}
    (hr : r.safe) (hp : Adequate p r u b) :
    Ends (specials r) d (fun t => scaled (row p d x t)) ((total p d x : ℚ)/2^212) := by
  intro ys hy len
  obtain ⟨y,z,rfl⟩ := hy
  unfold extra at len ⊢
  have le (v : ℕ) (h : v ≤ total p d x) :
      (v:ℚ)/2^212 ≤ (total p d x:ℚ)/2^212 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have one (hd : 1 ≤ d) :
      max (single p.y (row p d x (d-1)) 0 0) (single p.z (row p d x (d-1)) 0 0)
        ≤ total p d x := by
    unfold total
    dsimp only
    rw [if_pos hd]
    exact le_max_of_le_right (le_max_left _ _)
  by_cases hz : z=0 <;> by_cases hy : y=0 <;>
    simp only [hz,hy,if_true,if_false,List.nil_append,List.cons_append,List.length_nil,
      List.length_cons,Nat.sub_zero,run] at len ⊢
  · exact le _ (le_max_left _ _)
  · exact (single_le (hp.y y) _ 0 0).trans (le _ ((le_max_left _ _).trans (one len)))
  · exact (single_le (hp.z z) _ 0 0).trans (le _ ((le_max_right _ _).trans (one len)))
  · have sy := marked_safe hr.2.1 hr.2.2.2.1 2 y
    have sub : Under 1 ((marked 3 z r.z r.pz).step (scaled (row p d x (d-2))))
        (scaled (single p.z (row p d x (d-2)))) :=
      fun e l _ => single_le (hp.z z) _ e l
    refine (sub.step sy 0 0 le_rfl).trans ((single_le (hp.y y) _ 0 0).trans (le _ ?_))
    unfold total
    dsimp only
    rw [if_pos (show 2 ≤ d from len)]
    exact le_max_of_le_right (le_max_right _ _)


#print axioms rows_of_check
#print axioms ends_of_check
end Uniform2754.LateProduct.Axis
