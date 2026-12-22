import Uniform2754CompleteRecordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-- One slot, prior to convolution with later slots. A leaf consumes
no marks and a group accounts for one grade of the sorted list or packet. -/
inductive MarkerExpr
  | unit
  | zero
  | plus (l r : MarkerExpr)
  | scale (w : ℚ) (x : MarkerExpr)
  | branch (S : Finset ℕ) (child : ℕ → MarkerExpr)
  | group (v : Visit) (m : ℕ) (tail : MarkerExpr)

namespace MarkerExpr

def run : MarkerExpr → MarkerTest → ℚ
  | .unit, E => E 0 0 0
  | .zero, _ => 0
  | .plus x y, E => x.run E + y.run E
  | .scale w x, E => w * x.run E
  | .branch S f, E => ∑ k ∈ S, (f k).run E
  | .group v m x, E => ∑ xs ∈ pairSizes v m, pairCharge v xs * x.run (offsetTest E xs)

def packet (s : ℕ) (a : Fin 4) (base : ℕ) : ℕ → ℕ → MarkerExpr
  | 0,_ => .unit
  | l+1,g =>
    if g = 0 then .unit else
    .branch (Ico base (Wide.Repair.cut s a)) fun k =>
      .scale (ticketFactor s a k g) (.group (stampVisit s a k) 1
        (packet s a base l (g-capacity s a k)))

def ordered (s q : ℕ) (a : Fin 4) (policy : Policy) :
    ℕ → ℕ → ℕ → ℕ → MarkerExpr
  | 0,_,_,_ => .zero
  | fuel+1,j,r,g =>
    if Hybrid.feasible q s a j g then
      match Hybrid.stop policy j r g with
      | some l => packet s a j l g
      | none =>
        .branch ((range (r+1)).filter (fun m => m=0 ∨ (m-1)*capacity s a j < g)) fun m =>
          .group (stampVisit s a j) m
            (ordered s q a policy fuel (Hybrid.step j r m) (r-m) (g-m*capacity s a j))
    else .zero

def singleSlot (s q : ℕ) (a : Fin 4) (policy : Policy) (r g : ℕ) : MarkerExpr :=
  .plus (if 0 < g ∧ ¬(Hybrid.feasible q s a 1 g ∧ Hybrid.stop policy 1 r g = some 0) then .group (stampVisit s a 0) 1 .unit else .zero)
    (ordered s q a policy (Wide.Repair.cut s a+r+1) 1 r g)

def Agrees (E : ResultFee) (c : ℕ) (F : MarkerTest) :=
  ∀ xs, E xs (c+sizeTotal xs) = tally F xs

theorem Agrees.nil {E : ResultFee} {c : ℕ} {F : MarkerTest} (h : Agrees E c F) :
    E [] c = F 0 0 0 := by simpa [tally,sizeTotal,Colors.draws,returnTotal] using h []

theorem Agrees.next {E : ResultFee} {c m : ℕ} {F : MarkerTest} (h : Agrees E c F)
    {v : Visit} {xs : Sizes} (hx : xs ∈ pairSizes v m) :
    Agrees (queued E xs) (c+m) (offsetTest F xs) := by
  intro ys
  have even : xs.length % 2 = 0 := by obtain ⟨_,_,rfl⟩ := mem_image.mp hx; simp
  have sz : sizeTotal xs = m := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    simp [sizeTotal]
    have := mem_range.mp hr
    omega
  have t := h (xs ++ ys)
  rw [tally_append F xs ys even,show sizeTotal (xs ++ ys) = m + sizeTotal ys from by
    rw [←sz]; simp [sizeTotal],←Nat.add_assoc] at t
  exact t

theorem packet_eval (s : ℕ) (a : Fin 4) (base l g c : ℕ)
    {E : ResultFee} {F : MarkerTest} (h : Agrees E c F) :
    packetFold s a base l g c E = (packet s a base l g).run F := by
  induction l generalizing g c E F with
  | zero => exact h.nil
  | succ l ih =>
    rw [packetFold,packet]
    split
    · exact h.nil
    simp only [run]
    refine sum_congr rfl fun k _ => ?_
    apply congrArg (ticketFactor s a k g * ·)
    refine sum_congr rfl fun xs hx => ?_
    rw [ih _ _ (h.next hx)]

#print axioms packet_eval

end MarkerExpr

namespace MarkerExpr

def finishFee (s : ℕ) (a : Fin 4) (E : ResultFee) : RouteFee :=
  fun b h l xs c => packetFold s a b l h c (queued E xs)

theorem finish_next (s : ℕ) (a : Fin 4) (E : ResultFee) (xs : Sizes) :
    (fun k h l => queued (finishFee s a E k h l) xs) = finishFee s a (queued E xs) := by
  funext k h l ys c
  simp only [queued,finishFee]
  congr 1
  funext zs t
  simp only [queued,List.append_assoc]

theorem ordered_eval (s q : ℕ) (a : Fin 4) (policy : Policy) (fuel j r g c : ℕ)
    {E : ResultFee} {F : MarkerTest} (h : Agrees E c F) :
    routeFold s q a policy fuel j r g c (finishFee s a E) =
      (ordered s q a policy fuel j r g).run F := by
  induction fuel generalizing j r g c E F with
  | zero => rfl
  | succ fuel ih =>
    rw [routeFold,ordered]
    by_cases yes : Hybrid.feasible q s a j g
    · rw [if_pos yes,if_pos yes]
      cases Hybrid.stop policy j r g with
      | some l => exact packet_eval s a j l g c h
      | none =>
        simp only [run,finish_next]
        refine sum_congr rfl fun m _ => sum_congr rfl fun xs hx => ?_
        rw [ih _ _ _ _ (h.next hx)]
    rw [if_neg yes,if_neg yes,run]

theorem single_eval (s q : ℕ) (a : Fin 4) (policy : Policy) (r g c : ℕ)
    {E : ResultFee} {F : MarkerTest} (h : Agrees E c F) :
    recordFold s q a policy r g c E = (singleSlot s q a policy r g).run F := by
  rw [recordFold,singleSlot,run]
  refine congrArg₂ (· + ·) ?_ (ordered_eval _ _ _ _ _ _ _ _ c h)
  split
  · rw [run]
    refine sum_congr rfl fun xs hx => ?_
    have e := (h.next hx).nil
    simp only [queued,List.append_nil] at e
    rw [e,run]
  rfl

theorem single_bound (s q : ℕ) (a : Fin 4) (policy : Policy) (r g c : ℕ)
    {E : ResultFee} {F : MarkerTest} (h : Agrees E c F) (nn : ∀ xs t, 0 ≤ E xs t) :
    (∑ u ∈ recordCodes s q a policy r g c, recordPrice s r a u * E u.2.1 u.2.2) ≤
      (singleSlot s q a policy r g).run F :=
  (record_bound s q a policy r g c E nn).trans_eq (single_eval s q a policy r g c h)

#print axioms single_bound

end MarkerExpr

namespace MarkerExpr

/-- The continuation charges the number of marks, number of late marks,
and number of returning marks. -/
abbrev SlotPay := Fin 4 → ℕ → MarkerTest → ℚ

def Pays (s r q f : ℕ) (M : Menu) (W : SlotPay) :=
  ∀ a c (E : MarkerTest), (∀ j l y, 0 ≤ E j l y) →
    (singleSlot s q a (M a c) r (Wide.Repair.quota s q f a c)).run E ≤ W a c E

def shiftCounts (E : MarkerTest) (j l y : ℕ) : MarkerTest :=
  fun j' l' y' => E (j+j') (l+l') (y+y')

def byCounts (W : SlotPay) : Mask → ℕ → MarkerTest → ℚ
  | [],_,E => E 0 0 0
  | a::m,c,E => W a c fun j l y => byCounts W m (c+j) (shiftCounts E j l y)

theorem fold_nn (s r q f : ℕ) (M : Menu) (m : Mask) (c : ℕ)
    (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) :
    0 ≤ slotFold s r q f M m c E := by
  apply le_trans _ (fold_bound s r q f M m c E nn)
  exact sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (nn _ _ _)

theorem count_bound {W : SlotPay} {s r q f : ℕ} {M : Menu} (h : Pays s r q f M W)
    (positive : ∀ a c (E : MarkerTest), (∀ j l y, 0 ≤ E j l y) → 0 ≤ W a c E)
    (m : Mask) (c : ℕ) (E : MarkerTest) (nn : ∀ j l y, 0 ≤ E j l y) :
    slotFold s r q f M m c E ≤ byCounts W m c E ∧ 0 ≤ byCounts W m c E := by
  induction m generalizing c E with
  | nil => exact ⟨le_rfl,nn 0 0 0⟩
  | cons a m ih =>
    let cont := fun xs t => byCounts W m t (offsetTest E xs)
    let F := fun j l y => byCounts W m (c+j) (shiftCounts E j l y)
    have ok : Agrees cont c F := fun _ => rfl
    have fnn : ∀ j l y, 0 ≤ F j l y :=
      fun j l y => (ih (c+j) (shiftCounts E j l y) (fun _ _ _ => nn _ _ _)).2
    have pos : ∀ xs t, 0 ≤ cont xs t :=
      fun xs t => (ih t (offsetTest E xs) (fun _ _ _ => nn _ _ _)).2
    rw [byCounts,slotFold]
    refine ⟨?_,positive _ _ _ fnn⟩
    refine le_trans ?_ ((single_bound s q a (M a c) r _ c ok pos).trans (h a c F fnn))
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (ih u.2.2 (offsetTest E u.2.1) (fun _ _ _ => nn _ _ _)).1 (record_nn hu)

theorem count_slots {W : SlotPay} {s r q f : ℕ} {M : Policies} (p : Census)
    (h : Pays s r q f (M s (p.b+p.c+p.d)) W)
    (positive : ∀ a c (E : MarkerTest), (∀ j l y, 0 ≤ E j l y) → 0 ≤ W a c E)
    (σ : CarrierAccept.Shape) (m : Mask) :
    (slotPoly r q f s M p σ m).value ≤ byCounts W m (σ.1+σ.2.1) (requested σ) :=
  (slot_bound s r q f M p σ m).trans
    (count_bound h positive m _ _ (by intros; unfold requested; split <;> norm_num)).1

#print axioms count_slots

end MarkerExpr

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
