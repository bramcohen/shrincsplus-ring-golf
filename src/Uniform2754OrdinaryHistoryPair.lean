import Uniform2754OrdinaryHistoryFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {g : H → Status} {d : Fin 4}
variable {q z u : ℕ} {key : X → Fin u} {M N A : H → ℚ} {V Z : H → Finset X}
    {r : H → Choice} {b : H → Run} {T : ℕ → ℕ → ℚ} {x : Row H 8}

def both (a : H → Path) (w : Path) (q z : ℕ) (d : Fin 4) (x : Row H 8) :=
  possible a w d ∧ permits a w 32 q z (fun i => i ∈ loss a w 8 x)

theorem jointly [DecidableEq X] (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (mv : ∀ j,∀ y ∈ Z j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (d : Fin 4) (Y : Menu q z b x) :
    (∑ a ∈ Fintype.piFinset Z,Masks.ind (both (p ∘ a) w q z d x) * finalValue w (p ∘ a)) ≤
    ∑ i ∈ initial q z d r b, ∑ e ∈ Y.choices, (i.2 * e.2) *
      ∑ a ∈ Fintype.piFinset (pairBox p Z w (i.1,e.1)), finalValue w (p ∘ a) := by
  let B := fun i e : Plan H × ℚ => Fintype.piFinset (pairBox p Z w (i.1,e.1))
  let L := Fintype.piFinset Z
  let F := fun a : H → X => finalValue w (p ∘ a)
  have sub (i e) : B i e ⊆ L := fun a h =>
    Fintype.mem_piFinset.mpr fun j => (mem_filter.mp (Fintype.mem_piFinset.mp h j)).1
  have eq (i e) : (∑ a ∈ B i e,F a) =
      ∑ a ∈ L, if a ∈ B i e then F a else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i e)]
  change _ ≤ ∑ i ∈ initial q z d r b,∑ e ∈ Y.choices, (i.2 * e.2) * ∑ a ∈ B i e,F a
  simp_rw [eq,mul_sum]
  have swap (i : Plan H × ℚ) :
      (∑ e ∈ Y.choices,∑ a ∈ L, (i.2 * e.2) * (if a ∈ B i e then F a else 0)) =
      ∑ a ∈ L,∑ e ∈ Y.choices, (i.2 * e.2) * (if a ∈ B i e then F a else 0) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  have low : 0 ≤ F a := finalNN ..
  have nn (i) (hi : i ∈ initial q z d r b) (e) (he : e ∈ Y.choices) :
      0 ≤ (i.2 * e.2) * (if a ∈ B i e then F a else 0) :=
    mul_nonneg (mul_nonneg (safe hi).1 (Y.low e he)) (by split <;> first | exact low | exact le_rfl)
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨o,hit,ph⟩ := firstCover hq v h.1
      (fun j => mv j _ (Fintype.mem_piFinset.mp ha j))
      (fun j => mz j _ (Fintype.mem_piFinset.mp ha j))
    obtain ⟨t,ok,ht⟩ := approve (a:=p ∘ a) (w:=w) (r:=b) x
      (fun j => mz j _ (Fintype.mem_piFinset.mp ha j)) h.2
    have all := one_le_mul_of_one_le_of_one_le ph (Y.cover t ok)
    refine (mul_le_mul_of_nonneg_right all low).trans ?_
    simp_rw [sum_mul,mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro e he
    split
    · rename_i li
      split
      · rename_i le
        have mem : a ∈ B i e := Fintype.mem_piFinset.mpr fun j =>
          mem_filter.mpr ⟨Fintype.mem_piFinset.mp ha j,fun y hy => hit j y (li j y hy),
            fun y hy => (ht j y (le j y hy)).2⟩
        rw [if_pos mem]
      rw [mul_zero,zero_mul]
      exact nn i hi e he
    rw [zero_mul,zero_mul]
    exact nn i hi e he
  rw [zero_mul]
  exact sum_nonneg fun i hi => sum_nonneg (nn i hi)

def pairPrice (u : ℕ) (T : ℕ → ℕ → ℚ) (d : Fin 4) (r : H → Choice)
    (g : H → Status) (Y : Menu q z b x) :=
  max 0 (∑ i ∈ initial q z d r b,∑ e ∈ Y.choices, (i.2 * e.2) *
    pairCost (plainAfter g 8 b (fun _ => true)) u (i.1,e.1) T)

theorem pairBound [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (old : ∀ j, Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (d : Fin 4) (Y : Menu q z b x) :
    (∑ a ∈ Fintype.piFinset Z,Masks.ind (both (p ∘ a) w q z d x) * finalValue w (p ∘ a)) ≤
      (∏ j,N j)*pairPrice u T d r (afterwards 7 g defer r) Y := by
  have nn (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine (jointly hq v (r:=r) (fun j y hy => mv j y (sz j hy)) mz d Y).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nn j)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (safe hi).1 (Y.low e he))
  rw [pairCost,←amountScale]
  refine mixedCost hu hw (key:=key) ?_ T cap
  intro j
  have st : pairBox p Z w (i.1,e.1) j ⊆ Z j := filter_subset _ _
  let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j
  change Port p key w (pairBox p Z w (i.1,e.1) j) (pairStatus v (i.1 j) (e.1 j))
    (fun y => N j * pairWeight v u (i.1 j) (e.1 j) y)
  unfold v
  cases hf : i.1 j with
  | none =>
    exact enroll hu hw (mid j) (sz j) (nz j) st (r:=.plain (b j))
      (m:=true) (fun y hy => ⟨mz j y hy,trivial⟩) (next j) (e.1 j) (Y.dark e he j)
      (fun t ht _ hx => (mem_filter.mp hx).2.2 t ht)
  | some t =>
    obtain ⟨a,l⟩ := (safe hi).2 j t hf
    have one := mid j
    have two := next j
    have mm := mv j
    unfold plainAfter afterwards at one two ⊢
    rw [a] at one two mm ⊢
    exact double hu hw (old j) (sv j) (nv j) (sz j) (nz j) st
      (r:=.dark) (fun y hy => (mm y hy).1) (mz j) one two (some t) (e.1 j)
      (fun _ _ => ⟨rfl,l⟩) (Y.dark e he j)
      (fun t' ht _ hx => (mem_filter.mp hx).2.1 t' (hf.trans ht))
      (fun t' ht _ hx => (mem_filter.mp hx).2.2 t' ht)

#print axioms pairBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
