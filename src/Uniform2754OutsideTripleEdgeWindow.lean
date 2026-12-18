import Uniform2754OutsideTripleEdgePhysical
import Uniform2754OutsideTripleWindowBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Contacts Batch Function Tensor Repair Paths Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {k : Fin 3} {t n : ℕ}

def forecastG (n : ℕ) := Wave.window n (cap n) 35 1024

theorem preserve {a a' : Bucket n} {r : Ticket} {S : Finset (Fin n)} {b g : ℕ}
    (h : Chain k r a S b g)
    (eq : ∀ i u, u ≤ 10 → (Event.path k (a i)).site u = (Event.path k (a' i)).site u) :
    Chain k r a' S b g := by
  induction h with
  | finish u v => exact .finish u v
  | step mem lo up gap cost hi hit _ ih =>
    refine .step mem lo up gap cost hi ?_ ih
    unfold At at hit ⊢
    have t := ((mem_tokens _).mp mem).1
    rwa [←eq _ _ (by omega)]

def fixedW (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  Masks.ind (Chain k r a univ 0 (forecastG n) ∧ serves k r (tag k ∘ a))

theorem fixedSame (hj : 20 ≤ t) (ht : t ≤ 23)
    (r : Ticket) (a : Bucket n) (l : Fin n) (x y : Ticket)
    (h : retained k t x = retained k t y) :
    fixedW (n:=n) k r (update a l x) = fixedW (n:=n) k r (update a l y) := by
  have d : tag k ∘ update a l x = tag k ∘ update a l y := by
    funext b
    by_cases eq : b=l
    · subst b; simp only [comp_apply,update_self,sameTag h ht]
    simp only [comp_apply,update_of_ne eq]
  unfold fixedW
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr ⟨fun p => preserve p ?_,fun p => preserve p ?_⟩ Iff.rfl
  all_goals
    intro i u hu
    by_cases eq : i=l
    · subst i; simp only [update_self]; apply prior (t:=t) <;> first | exact h | exact h.symm | omega
    simp only [update_of_ne eq]
theorem fixedRepair (hj : 20 ≤ t) (ht : t ≤ 23) (hn : n ≤ 28)
    (r : Ticket) :
    mass (fixedW (n:=n) k r) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a,fixedW (n:=n) k r a := by
  have nn : ∀ a,0 ≤ fixedW (n:=n) k r a := fun _ => indNN _
  have affordableAll (e : Token) (he : e ∈ tokens) :
      affordable k t r (fixedW (n:=n) k r) e := by
    refine ⟨fun _ => 1/2047,fun _ => by norm_num,?_,?_⟩
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have b : (n:ℚ) ≤ 28 := by exact_mod_cast hn
      linarith only [b]
    intro l
    have lim := ((mem_tokens _).mp he).1
    refine stable (s:=t-10+e.1) (by omega) (by omega) nn ?_
    intro a x y _ h
    exact (fixedSame hj ht r a l x y (Window.keep h (by omega) (by omega) (by omega))).le
  let P : Budget k t r (fixedW (n:=n) k r) :=
    ⟨fun L => mass (fixedW (n:=n) k r) (realizes k t r L),fun _ => le_rfl,
      fun ok e he => poolRow nn ok (affordableAll e he)⟩
  have h := conditional nn P (by omega) hn
  rw [←emptyHistory k t r (fixedW (n:=n) k r)]
  exact h

set_option linter.constructorNameAsVariable false in
theorem fixedContact (r : Ticket) (i : Fin n) (b : Bool) :
    mass (fixedW (n:=n) k r) (fun a => contactAt k r b (a i)) ≤
      1/2047 * ∑ a, fixedW (n:=n) k r a := by
  have nn : ∀ a,0 ≤ fixedW (n:=n) k r a := fun _ => indNN _
  unfold mass
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge (contactAt k r b) (Window.same k 12) (fun x => fixedW (n:=n) k r (update a i x))
    (1/2047) (fun _ => nn _) (by norm_num) ?_ ?_
  · intro x y z px py u w
    apply Window.unique u w (by decide)
    unfold contactAt at px py
    have h := Geometry.childInjective (eqChild _ _ _ _ (px.symm.trans py))
    apply Fin.ext
    unfold Geometry.same at h
    change ((Event.path k x).site 23).val = ((Event.path k y).site 23).val
    omega
  intro x _
  rw [←sum_filter]
  have e : (∑ z ∈ univ.filter (Window.same k 12 x), fixedW (n:=n) k r (update a i z)) =
      ∑ _z ∈ univ.filter (Window.same k 12 x), fixedW (n:=n) k r (update a i x) := by
    apply sum_congr rfl
    intro z hz
    rw [mem_filter] at hz
    exact (fixedSame (k:=k) (t:=22) (by omega) (by decide) r a i x z
      (Window.keep (k:=k) (s:=12) (t:=22) (x:=x) (y:=z) hz.2 (by decide) (by decide) (by decide))).symm
  rw [e,sum_const,nsmul_eq_mul]
  have c : (2047:ℚ) ≤ (univ.filter (Window.same k 12 x)).card := by
    exact_mod_cast Window.count k (s:=12) (by decide) x
  exact le_trans (le_of_eq (by ring :
    fixedW (n:=n) k r (update a i x) = 1/2047*(2047*fixedW (n:=n) k r (update a i x))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (nn _)) (by norm_num))

theorem fixedCover (hn : n ≤ 28) (r : Ticket) (a : Bucket n)
    (h : deepAt 0 k n a r) :
    fixedW (n:=n) k r a = 1 ∧ (repair 23 k n a r ∨ ∃ i b,contactAt k r b (a i)) := by
  have reg : regularHit k n a r := h.1
  constructor
  · have u := physical h hn
    have g := (serves_iff k r a).mpr reg.2
    unfold fixedW Masks.ind forecastG
    rw [if_pos (And.intro u g)]
  by_cases f : repair 23 k n a r
  · exact Or.inl f
  obtain ⟨i,hi⟩ := TwoCut.contact 23 (by decide) reg (fun e => f e.1)
  rcases hi with l|l
  · exact Or.inr ⟨i,false,l⟩
  exact Or.inr ⟨i,true,l⟩

theorem fixedMean (hn : n ≤ 28) (r : Ticket) :
    (avg fun a => Masks.ind (deepAt 0 k n a r)) ≤
      (678/1000000 + 2*n/2047) * avg (fixedW (n:=n) k r) := by
  let W := fixedW (n:=n) k r
  let B := fun (z : Fin n × Bool) (a : Bucket n) => contactAt k r z.2 (a z.1)
  have h := unionCost (fun a => deepAt 0 k n a r) (fun a => repair 23 k n a r) B W
    (fun _ => indNN _) (by
      intro a hit
      obtain ⟨paid,rep|⟨i,b,yes⟩⟩ := fixedCover hn r a hit
      · exact ⟨paid,Or.inl rep⟩
      exact ⟨paid,Or.inr ⟨(i,b),yes⟩⟩)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have c := sum_le_sum (s:=univ) (fun z : Fin n × Bool => fun _ =>
    fixedContact (k:=k) r z.1 z.2)
  refine h.trans ((add_le_add (fixedRepair (k:=k) (t:=23) (by decide) (by decide) hn r) c).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring


#print axioms fixedMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
