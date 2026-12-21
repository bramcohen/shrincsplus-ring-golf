import Uniform2754CarrierThirdPaths
import Uniform2754CarrierThirdShift

/-! Fix one path and collect the triangular grid into physical lanes
on one output band. S is one third of the first moment variable. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2200000

variable {R : Type*} [CommSemiring R]

def term (ι : ℚ →+* R) (A B S D : R) (p M j d : ℕ) (q : ℚ) :=
  A^p * B^d * S^j * D^(M-j-d) * ι q

def physical (ι : ℚ →+* R) (A B S D : R) (Z : Finset Census)
    (w : Block) (x b c : ℕ) :=
  ∑ z ∈ Z, ι (lane false w (source w x b c) z) * moment A B (D+2*S) D z

theorem from_point (ι : ℚ →+* R) (A B S D : R)
    (r : ThirdMenu) (L k i x b c M : ℕ) (ws : List ℕ) (hb : b ≤ L)
    (Z : Finset Census) (p : ℕ) (hp : p = r.a-k+(indices ws).2.1)
    (hz : ∀ z, z ∈ Z ↔ slice (band k p M) z) :
    let d := (indices ws).1-(indices ws).2.1+x
    (∑ j ∈ range (L+1), if d+j ≤ M then
      term ι A B S D p M j d (r.mass L j x i b c *
        value (block r k i ws) (b-j+c) (M-j-d)) else 0) =
      ι (r.incoming L i x b c) * physical ι A B S D Z (block r k i ws) x b c := by
  subst p
  unfold physical
  rw [grouped ι A B (D+2*S) D (2*S) rfl _ _ _ _ M Z hz]
  dsimp only
  have sub : range (b+1) ⊆ range (L+1) := range_mono (by omega)
  refine (sum_subset sub ?_).symm.trans ?_
  · intro j _ hj
    have lt : b < j := by simp only [mem_range] at hj; omega
    simp [term,ThirdMenu.mass,Nat.choose_eq_zero_of_lt lt]
  · rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [block]
    simp only [term,ThirdMenu.mass,map_mul,map_pow,map_ofNat,map_natCast,
      show M-j-((indices ws).1-(indices ws).2.1+x) =
        M-((indices ws).1-(indices ws).2.1+x+j) by omega]
    by_cases h : (indices ws).1-(indices ws).2.1+x+j ≤ M
    · simp only [h,if_true,mul_pow]
      ring
    · simp [h]

def physicalPath (ι : ℚ →+* R) (A B S D : R) (Z : Finset Census)
    (r : ThirdMenu) (L k : ℕ) (ws : List ℕ) :=
  ∑ x ∈ range (L+1), ∑ i ∈ range (r.a+1), ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
    ι (r.incoming L i x b c) * physical ι A B S D Z (block r k i ws) x b c

theorem from_path (ι : ℚ →+* R) (A B S D : R)
    (r : ThirdMenu) (L k M : ℕ) (ws : List ℕ) (hm : M ≤ L)
    (Z : Finset Census) (p : ℕ) (hp : p = r.a-k+r.menu.input.e)
    (hz : ∀ z, z ∈ Z ↔ slice (band k p M) z)
    (valid : (indices ws).2.1 ≤ (indices ws).1) (hit : (indices ws).2.1 = r.menu.input.e) :
    (∑ j ∈ range (M+1), ∑ d ∈ range (M-j+1), ∑ v ∈ range (d+1),
      term ι A B S D p M j d (selected r L k j d (M-j-d) v ws)) =
    physicalPath ι A B S D Z r L k ws := by
  have eq (j d v : ℕ) :
      term ι A B S D p M j d (selected r L k j d (M-j-d) v ws) =
      if (indices ws).1 = v+(indices ws).2.1 then
        term ι A B S D p M j d (path r L k j (d-v) (M-j-d) ws) else 0 := by
    by_cases h : (indices ws).1 = v+r.menu.input.e <;> simp [term,selected,hit,h]
  simp only [eq]
  rw [_root_.Uniform2754.CarrierThird.shift_square L M _ _ hm valid
    (fun j d x => term ι A B S D p M j d (path r L k j x (M-j-d) ws))]
  unfold physicalPath
  refine sum_congr rfl fun x _ => ?_
  have expand (P : Prop) [Decidable P] (n : ℕ) (f : ℕ → R) :
      (if P then ∑ i ∈ range n, f i else 0) = ∑ i ∈ range n, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  simp only [path,term,map_sum,mul_sum,expand]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  exact from_point ι A B S D r L k i x b c M ws (Nat.le_of_lt_succ (mem_range.mp hb))
    Z p (by rw [hit,hp]) hz

def charged (ι : ℚ →+* R) (A B S D : R) (Z : Finset Census)
    (r : ThirdMenu) (L k : ℕ) (ws : List ℕ) :=
  if (indices ws).2.1 = r.menu.input.e then physicalPath ι A B S D Z r L k ws else 0

theorem paths_cost (ι : ℚ →+* R) (A B S D : R)
    (r : ThirdMenu) (L k M : ℕ) (hm : M ≤ L)
    (Z : Finset Census) (p : ℕ) (hp : p = r.a-k+r.menu.input.e)
    (hz : ∀ z, z ∈ Z ↔ slice (band k p M) z)
    (ps : List (List ℕ)) (valid : ∀ ws ∈ ps, (indices ws).2.1 ≤ (indices ws).1) :
    (∑ j ∈ range (M+1), ∑ d ∈ range (M-j+1), ∑ v ∈ range (d+1),
      term ι A B S D p M j d (ps.map (selected r L k j d (M-j-d) v)).sum) =
    (ps.map (charged ι A B S D Z r L k)).sum := by
  induction ps with
  | nil => simp [term]
  | cons w ps ih =>
    have add (j d : ℕ) (a b : ℚ) : term ι A B S D p M j d (a+b) =
        term ι A B S D p M j d a + term ι A B S D p M j d b := by simp [term,mul_add]
    simp only [List.map_cons,List.sum_cons,add,sum_add_distrib,
      ih (fun ws hw => valid ws (by simp [hw]))]
    congr 1
    by_cases hit : (indices w).2.1 = r.menu.input.e
    · rw [charged,if_pos hit]
      exact from_path ι A B S D r L k M w hm Z p hp hz (valid _ (by simp)) hit
    · simp [charged,term,selected,hit]

def menuCost (ι : ℚ →+* R) (A B S D : R) (Z : Finset Census) (L k : ℕ) (r : ThirdMenu) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (charged ι A B S D Z r L k)).sum

def admissibleMenu (k p : ℕ) (r : ThirdMenu) :=
  k ≤ r.a ∧ p = r.a-k+r.menu.input.e ∧ r.menu.input.fs.length ≤ 4 ∧
    ∀ ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a, (indices ws).2.1 ≤ (indices ws).1

theorem row_cost (ι : ℚ →+* R) (A B S D : R)
    (rs : List ThirdMenu) (L k M : ℕ) (hm : M ≤ L)
    (Z : Finset Census) (p : ℕ) (hz : ∀ z, z ∈ Z ↔ slice (band k p M) z)
    (ok : ∀ r ∈ rs, admissibleMenu k p r) :
    (∑ j ∈ range (M+1), ∑ d ∈ range (M-j+1),
      term ι A B S D p M j d (ThirdMenu.cost L j d (M-j-d) rs)) =
      (rs.map (menuCost ι A B S D Z L k)).sum := by
  induction rs with
  | nil => simp [term,ThirdMenu.cost]
  | cons r rs ih =>
    obtain ⟨hk,hp,len,valid⟩ := ok r (by simp)
    have sub := ih (fun s hs => ok s (by simp [hs]))
    simp only [ThirdMenu.cost,term,List.map_cons,List.sum_cons,map_add,mul_add,sum_add_distrib] at sub ⊢
    rw [sub]
    congr 1
    simp only [fee_paths r L k _ _ _ hk len,map_sum,mul_sum]
    exact paths_cost ι A B S D r L k M hm Z p hp hz _ valid

#print axioms row_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
