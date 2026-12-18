import Uniform2754OutsideTripleOverlapBound
import Uniform2754OutsideTripleOverlapAverage
import Uniform2754OutsideTripleOverlapPrice
import Uniform2754OutsideTripleFutureRate
import Uniform2754OutsideTripleWindowOffer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {F : Finset (Fin n)} {v : Bucket n}

theorem init (m : ℕ) : fee m 0 0 = bill 0 m := by
  by_cases h : m < 21
  · exact start ⟨m,h⟩
  rw [fee,if_neg (by omega),bill,if_neg h]

/-- Only the left prefix of probes up to 62−3d must survive.
The prescribed labels outside B can only shadow the omitted tail. -/
def Plan (k : Fin 3) (t : ℕ) (r : Ticket) (v : Bucket n)
    (A F : Finset (Fin n)) (m : ℕ) :=
  ∃ d, ∃ B ⊆ A, d + load k t r v B ≤ m + load k t r v F ∧
    ∀ i ∈ A, i ∉ B → ∀ z, z+3*d < 62 → ¬ Blocked k t r (v i) z

theorem prescribed {A : Finset (Fin n)} {m : ℕ} (sub : F ⊆ A)
    (plan : Plan k t r v A F m) (pos : ∀ a,0 ≤ W a) (R : free k t r W A)
    (pin : ∀ i ∈ A, Fixed W i (v i))
    (small : (univ \ A).card ≤ 26) (hn : n ≤ 28) (ht : t < 44) :
    (scale:ℚ)*mass W (fun a => repair t k n a r) ≤
      ∑ a, (bill 0 (m+load k t r a F):ℚ)*W a := by
  obtain ⟨d,B,inc,lim,silent⟩ := plan
  have pay := run (v:=v) d pos R small 0 0 .start le_rfl B inc
  rw [init] at pay
  refine le_trans ?_ (pay.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i event
      by_cases weight : W a = 0
      · simp [weight]
      have yes : omitPending d v A B k t r univ [] 0 0 a := by
        refine ⟨by simp [realizes],?_⟩
        intro b _ hb clear
        obtain ⟨e,he,hit,i,here⟩ := wholeCover event ht hn (b:=b) (by omega)
        refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
        intro paid
        have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
        rw [eq] at here
        by_cases mem : i ∈ B
        · exact clear i mem ⟨e,he,hit,here⟩
        exact silent i paid mem b hb ⟨e,he,hit,here⟩
      rw [if_pos yes]
    exact ite_nonneg (pos a) le_rfl
  simp only [mass,realizes,List.not_mem_nil,false_implies,implies_true,if_true,mul_sum]
  apply sum_le_sum
  intro a _
  by_cases h : W a=0
  · simp [h]
  have eq : load k t r v F = load k t r a F := by
    apply sum_congr rfl
    intro i hi
    have hi' : a i = v i := by by_contra ne;exact h (pin i (sub hi) a ne)
    rw [hi']
  rw [←eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (monoBill (by decide : 0 ≤ 8) lim)) (pos a)

theorem groupFree (R : free k t r W F) (y : ↥F → Ticket) :
    free k t r (groupWeight W F y) F := by
  intro j hj e he a
  have same (x : Ticket) : groupView F (update a j x) = groupView F a := by
    funext i
    exact update_of_ne (show i.val ≠ j from fun h => hj (h ▸ i.property)) _ _
  simp only [groupWeight,same]
  by_cases eq : groupView F a = y
  · simp only [if_pos eq]
    exact R j hj e he a
  simp only [if_neg eq,ite_self,sum_const_zero,mul_zero,le_refl]

theorem weighted {A : Finset (Fin n)} {m : ℕ} (sub : F ⊆ A)
    (plan : ∀ a, W a ≠ 0 → Plan k t r a A F m)
    (pos : ∀ a,0 ≤ W a) (R : free k t r W A)
    (small : (univ \ A).card ≤ 26) (hn : n ≤ 28) (ht : t < 44) :
    (scale:ℚ) * mass W (fun a => repair t k n a r) ≤
      ∑ a, (bill 0 (m+load k t r a F):ℚ)*W a := by
  have split : (∑ a, (bill 0 (m+load k t r a F):ℚ)*W a) =
      ∑ y : ↥A → Ticket, ∑ a, (bill 0 (m+load k t r a F):ℚ)*groupWeight W A y a := by
    rw [sum_comm (s:=(univ : Finset (↥A → Ticket)))]
    apply sum_congr rfl
    intro a _
    rw [←mul_sum]
    simp [groupWeight]
  rw [split,groupSum W A,mul_sum]
  apply sum_le_sum
  intro y _
  let U := groupWeight W A y
  by_cases active : ∃ a, U a ≠ 0
  · obtain ⟨w,nz⟩ := active
    have eq : groupView A w = y := by by_contra e;exact nz (if_neg e)
    have pin (i) (mem : i ∈ A) : Fixed U i (w i) := by
      intro a dif
      apply if_neg
      intro g
      exact dif (congrFun (g.trans eq.symm) ⟨i,mem⟩)
    have good := plan w (by simpa [U,groupWeight,eq] using nz)
    exact prescribed sub good (fun _ => ite_nonneg (pos _) le_rfl) (groupFree R y) pin small hn ht
  have zero : ∀ a,U a=0 := by simpa using active
  change _ * mass U _ ≤ ∑ a, _ * U a
  simp [mass,zero]

theorem reserve {A : Finset (Fin n)} {m : ℕ} (sub : F ⊆ A)
    (plan : ∀ a,W a ≠ 0 → Plan k t r a A F m)
    (pos : ∀ a,0 ≤ W a) (R : free k t r W A)
    (H : short k t r W F) (small : (univ \ A).card ≤ 26)
    (few : F.card ≤ 8) (hn : n ≤ 28) (ht : t < 44) :
    mass W (fun a => repair t k n a r) ≤ (bill F.card m:ℚ)/scale * ∑ a,W a := by
  have w := average m pos H (show F ⊆ F from Subset.rfl) 0 (by omega)
  rw [zero_add] at w
  have z := (weighted sub plan pos R small hn ht).trans w
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc,mul_div_cancel₀ _ (by unfold scale;positivity : (scale:ℚ) ≠ 0)]
  exact z

theorem bound (pos : ∀ a,0 ≤ W a) (R : free k t r W F)
    (H : short k t r W F) (small : (univ \ F).card ≤ 26)
    (few : F.card ≤ 8) (hn : n ≤ 28) (ht : t < 44) :
    mass W (fun a => repair t k n a r) ≤ (cents F.card:ℚ)/1000000 * ∑ a,W a := by
  have rhs := reserve (m:=0) (show F ⊆ F from Subset.rfl)
    (fun _ _ => ⟨0,F,Subset.rfl,le_rfl,fun i mem no => False.elim (no mem)⟩)
    pos R H small few hn ht
  have lim : 1000000 * bill F.card 0 ≤ scale * cents F.card := endCost ⟨F.card,by omega⟩
  have cap : (1000000:ℚ) * bill F.card 0 ≤ (scale:ℚ) * cents F.card := by exact_mod_cast lim
  apply rhs.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => pos a)
  rw [div_le_div_iff₀ (by unfold scale; positivity) (by norm_num)]
  linarith only [cap]

#print axioms bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000
set_option linter.constructorNameAsVariable false

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ} {F : Finset (Fin n)}

theorem earlyDepth {x : Ticket} {c : ℕ} (low : c < 6) (hit : depth k t r x = c) :
    ∃ q : ℕ, q ≤ 2^c ∧ At k t r (c,q) x := by
  unfold depth at hit
  split at hit
  · rename_i h
    subst c
    exact ⟨h.choose.2, ((mem_tokens _).mp h.choose_spec.1).2, h.choose_spec.2⟩
  omega

theorem shortDepth (early : 10 ≤ t) (late : t ≤ 23) (pos : ∀ a,0 ≤ W a)
    (cond : ∀ i ∈ F, ∀ a x y, Window.same k (t-12) x y →
      W (update a i x) ≤ W (update a i y)) : short k t r W F := by
  intro i hi a c low
  let j := min 2 (t-10)+c
  let V : Ticket → ℚ := fun x => W (update a i x)
  have bound (z : ℤ) := blockPrice (k:=k) (s:=t-12) (t:=t) (c:=c) (l:=z) (r:=r) (a:=j)
    (by unfold j;omega) (by omega) (by unfold j;omega) V
    (fun _ => pos _) (cond i hi a)
  have vpos : 0 ≤ ∑ x,V x := sum_nonneg fun _ _ => pos _
  have bpos (z : ℤ) (x : Ticket) : 0 ≤ if Window.block k t r c j z x then V x else 0 :=
    ite_nonneg (pos _) le_rfl
  by_cases eq : j=c
  · have both := add_le_add (bound 0) (bound (2^c))
    refine le_trans ?_ (both.trans ?_)
    · rw [←sum_add_distrib]
      apply sum_le_sum
      intro x _
      split
      · rename_i h
        obtain ⟨q,le,here⟩ := earlyDepth low h
        rcases le.eq_or_lt with qeq|lt
        · have y : Window.block k t r c j (2^c) x := by
            refine ⟨q,?_,?_,here⟩
            · exact_mod_cast qeq.ge
            rw [qeq,Nat.cast_pow,Nat.cast_ofNat]
            have := Geometry.size_pos j
            omega
          rw [if_pos y]
          exact le_add_of_nonneg_left (bpos 0 x)
        have y : Window.block k t r c j 0 x := by
          refine ⟨q,by omega,?_,here⟩
          rw [zero_add,eq]
          unfold Geometry.size
          exact_mod_cast lt
        rw [if_pos y]
        exact le_add_of_nonneg_right (bpos _ _)
      exact add_nonneg (bpos _ _) (bpos _ _)
    rw [←add_mul,eq,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [show (0:ℚ) ≤ 2^c by positivity]) vpos
  have gt : c < j := by unfold j at *;omega
  refine le_trans ?_ ((bound 0).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (show j ≤ 2+c by unfold j;omega)) (by norm_num)) vpos))
  apply sum_le_sum
  intro x _
  split
  · rename_i good
    obtain ⟨q,le,here⟩ := earlyDepth low good
    have b : Window.block k t r c j 0 x := by
      refine ⟨q,by omega,?_,here⟩
      rw [zero_add]
      unfold Geometry.size
      exact_mod_cast le.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) gt)
    rw [if_pos b]
  exact bpos _ _

theorem window (early : 10 ≤ t) (late : t ≤ 23) (pos : ∀ a,0 ≤ W a)
    (plain : ∀ i, i ∉ F → ∀ a x y, retained k t x = retained k t y →
      W (update a i x) ≤ W (update a i y))
    (cond : ∀ i ∈ F, ∀ a x y, Window.same k (t-12) x y →
      W (update a i x) ≤ W (update a i y))
    (hn : n ≤ 28) (lo : 2 ≤ F.card) (hi : F.card ≤ 8) :
    mass W (fun a => repair t k n a r) ≤ (cents F.card:ℚ)/1000000 * ∑ a,W a := by
  have small : (univ \ F).card ≤ 26 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  refine bound pos ?_ (shortDepth early late pos cond) small hi hn (by omega)
  intro i h e he
  have lim := ((mem_tokens _).mp he).1
  refine stable (s:=t-10+e.1) (by omega) (by omega) pos ?_
  intro a x y _ hxy
  exact plain i h a x y (Window.keep hxy (by omega) (by omega) (by omega))

#print axioms window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
