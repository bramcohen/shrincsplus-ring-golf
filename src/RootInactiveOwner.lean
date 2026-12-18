import Owners
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Mean Finset _root_.Short2755.Primary.Grid.Join.Measure Windows Credit Coverage Shared RootPrice
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
variable {u : ℕ}
open Rare
def top64 (c : Choice) := 64*c.u.val+8*c.leaf 2+c.leaf 3
theorem start64 (c : Choice) : ownerAt 64 c 2 = top64 c % 2049 := by
  have b : c.leaf 2 < 8 := leaf_lt c 2
  have d : c.leaf 3 < 8 := leaf_lt c 3
  have h3 : ∀ z < 8, 2*(2*(z/4%2)+z/2%2)+z%2 = z := by decide
  have p := h3 _ b
  have q := h3 _ d
  have hx := c.u.isLt
  have push (x y : ℕ) : (2*(x%2049)+y)%2049 = (2*x+y)%2049 := by
    have h : 2*(x%2049) ≡ 2*x [MOD 2049] := (Nat.ModEq.refl 2).mul (Nat.mod_mod _ _)
    exact h.add_right y
  norm_num [ownerAt,through,step,width,code,Whole2049.bit,roundL,top64,push,Nat.mod_eq_of_lt hx]
  apply congrArg (fun x : ℕ => x % 2049)
  omega

theorem smallPos64 (hu : u=64) (c : Choice) (r d : ℕ) :
    pos u c r d < 2049 := by
  suffices ∀ x < 2049, ∀ n, through u c r x n < 2049 by
    unfold pos
    apply this
    cases r with
    | zero => rw [ownerAt]; subst u; omega
    | succ r =>
      rw [ownerAt]
      have hp : 0 < width u r := by unfold width roundL; split_ifs <;> omega
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hn,through]
      unfold step
      split <;> omega
  intro x hx n
  cases n with
  | zero => exact hx
  | succ n => rw [through]; unfold step; split <;> omega

theorem undo64 (hu : u=64) (c e : Choice) (r d : ℕ)
    (ok : r<13 ∨ r=13 ∧ d≤2)
    (bits : ∀ k<d, Whole2049.bit c (code u r) k = Whole2049.bit e (code u r) k)
    (h : pos u c r d = pos u e r d) : ownerAt u c r = ownerAt u e r := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have m : ¬(r=13 ∧ d+1=width u r) := by
      rintro ⟨rfl,h⟩
      change d+1=3 at h
      omega
    apply ih (by omega) (fun k hk => bits k (by omega))
    change step u r d (pos u c r d) (Whole2049.bit c (code u r) d) =
      step u r d (pos u e r d) (Whole2049.bit e (code u r) d) at h
    simp only [step,if_neg m,bits d (Nat.lt_succ_self _)] at h
    have f : 2 * pos u c r d ≡ 2 * pos u e r d [MOD 2049] :=
      Nat.ModEq.add_right_cancel' (Whole2049.bit e (code u r) d) h
    have g := f.mul_left 1025
    rw [Nat.ModEq] at g
    have := smallPos64 hu c r d
    have := smallPos64 hu e r d
    omega
theorem saved64 (hu : u=64) (c e : Choice)
    (he : ownerAt u c 14 = ownerAt u e 14) (hl : Rare.label u c = Rare.label u e) : c = e := by
  simp only [Rare.label,Prod.mk.injEq,Fin.mk.injEq] at hl
  obtain ⟨h9,hr,h1,hmid,half,rem⟩ := hl
  have h1 : c.leaf 1 = e.leaf 1 := congrArg Fin.val h1
  have h14 : c.leaf 14 = e.leaf 14 := congrArg Fin.val (Prod.mk.inj rem).1
  have hw := (Prod.mk.inj rem).2
  have h13c : c.leaf 13 < 8 := leaf_lt c 13
  have h13e : e.leaf 13 < 8 := leaf_lt e 13
  change (2*pos u c 13 2+Whole2049.bit c 13 2)%512 = (2*pos u e 13 2+Whole2049.bit e 13 2)%512 at he
  norm_num [Whole2049.bit,roundL] at he
  have l13 : c.leaf 13 = e.leaf 13 := by omega
  have hpos : pos u c 13 2 = pos u e 13 2 := by omega
  have base := undo64 hu c e 13 2 (by omega) (by intro j _; simp [Whole2049.bit,code,l13]) hpos
  have mid (j : ℕ) (a : 4 ≤ j) (b : j ≤ 12) : c.leaf j = e.leaf j := by
    have v := congrArg Fin.val (congrFun hmid ⟨j-4,by omega⟩)
    simp only [Nat.sub_add_cancel a] at v
    exact v
  have h3 : c.leaf (code u 3) = e.leaf (code u 3) := by
    have a : c.leaf 0 < 16 := leaf_lt c 0
    have b : c.leaf 3 < 8 := leaf_lt c 3
    have a' : e.leaf 0 < 16 := leaf_lt e 0
    have b' : e.leaf 3 < 8 := leaf_lt e 3
    subst u <;> norm_num [code,remLeaf] at hr ⊢ <;> omega
  have slots (r : ℕ) (a : 2 ≤ r) (b : r ≤ 12) : c.leaf (code u r) = e.leaf (code u r) := by
    by_cases g : r = 2
    · subst r; exact h1
    by_cases k : r = 3
    · subst r; exact h3
    rw [show code u r = r by unfold code; split <;> omega]
    exact mid r (by omega) b
  have rewind (r : ℕ) (a : 2 ≤ r) (b : r ≤ 13)
      (hc : ownerAt u c r = ownerAt u e r) : ownerAt u c 2 = ownerAt u e 2 := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases g : r+1=2
      · rwa [g] at hc
      apply ih (by omega) (by omega)
      apply undo64 hu c e r (width u r) (by omega) _ hc
      intro j _
      unfold Whole2049.bit
      rw [slots r (by omega) (by omega)]
  have start := rewind 13 (by decide) (by decide) base
  rw [hu,start64,start64] at start
  have ini : c.u.val = e.u.val ∧ c.leaf 0 = e.leaf 0 ∧ c.leaf 2 = e.leaf 2 ∧ c.leaf 3 = e.leaf 3 := by
    have a : c.leaf 0 < 16 := leaf_lt c 0
    have b : c.leaf 3 < 8 := leaf_lt c 3
    have a' : e.leaf 0 < 16 := leaf_lt e 0
    have b' : e.leaf 3 < 8 := leaf_lt e 3
    have z : c.leaf 2 < 8 := leaf_lt c 2
    have z' : e.leaf 2 < 8 := leaf_lt e 2
    subst u
    norm_num [remLeaf] at hr
    have eq : c.u.val/32 = e.u.val/32 := by omega
    have a1 : top64 c < top64 e + 2049 := by unfold top64; omega
    have a2 : top64 e < top64 c + 2049 := by unfold top64; omega
    have ee : top64 c = top64 e := by
      have y1 := Nat.mod_add_div (top64 c) 2049
      have y2 := Nat.mod_add_div (top64 e) 2049
      rcases lt_trichotomy (top64 c / 2049) (top64 e / 2049) with l|l|l <;> omega
    unfold top64 at ee
    omega
  apply choiceEquiv.injective
  refine Prod.ext (Fin.ext ini.1) (Prod.ext ?_ hw)
  change c.lf = e.lf
  funext i
  apply Fin.ext
  rw [←leaf_eq,←leaf_eq]
  by_cases mm : 4 ≤ i.val ∧ i.val ≤ 12
  · exact mid _ mm.1 mm.2
  have ii : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases ii with x|x|x|x|x|x <;> rw [x] <;> omega

theorem bound (u : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (j : ℕ) :
    umean Choice (fun t => if ownerAt u t 14 = j then 1 else 0) ≤ 9/4096 := by
  let s := univ.filter fun c : Choice => ownerAt u c 14 = j
  have hi : ∀ x y, ownerAt u x 14 = ownerAt u y 14 → Rare.label u x = Rare.label u y → x=y := by
    rcases hu with h|h|h
    · exact saved (.inl h)
    · exact saved (.inr h)
    · exact saved64 h
  have h : s.card ≤ Fintype.card Label := smallFiber (fun t => ownerAt u t 14) (Rare.label u) j hi
  have h' : s.card * 4096 ≤ 9 * Fintype.card Choice := by
    apply (Nat.mul_le_mul_right 4096 h).trans
    rw [card_choice]
    norm_num [Label,Fintype.card_fun]
  unfold umean
  rw [sum_boole,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h'
#print axioms bound
end Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
