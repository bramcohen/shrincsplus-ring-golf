import Uniform2752LargeFirstGuardGroups
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

def atCenter (s : L → Site) (x : Site) := univ.filter fun l => s l = x

def positioned (s : L → Site) (x : Site) (g : Fin h → L) (d : Fin h → Shift) :=
  Function.Injective g ∧ (∀ j, g j ∉ atCenter s x) ∧ ∀ j, s (g j) = x + siteOf (d j)

def goodColumns (s : L → Site) (x : Site) (g : Fin h → L) (t : Column) (a : L → Column) :=
  Witness.covers (fun l => supplies (realize (s l) (a l)) (realize x t)) (atCenter s x) g

theorem both_inj {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (e : Fin c ≃ ↥(atCenter s x)) :
    Function.Injective (Sum.elim (fun i => (e i).val) g) := by
  rintro (i|j) (u|v) eq
  · exact congrArg Sum.inl (e.injective (Subtype.ext eq))
  · exact (ok.2.1 v ((show (e i).val = g v from eq) ▸ (e i).property)).elim
  · exact (ok.2.1 j ((show (e u).val = g j from eq.symm) ▸ (e u).property)).elim
  exact congrArg Sum.inr (ok.1 eq)

theorem guard_draw {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (e : Fin c ≃ ↥(atCenter s x))
    (t : Column) (a : L → Column) (hit : goodColumns s x g t a) :
    Guard (drawn x (fun i => a (e i).val) (fun j => (d j,a (g j)))) (realize x t) := by
  apply (splitGuard _ _).mpr
  intro i
  rcases hit.2.2.2 i with ⟨l,hl,yes⟩|⟨j,yes⟩
  · obtain ⟨u,hu⟩ := e.surjective ⟨l,hl⟩
    refine ⟨Sum.inl u,?_⟩
    rw [show s l = x from (mem_filter.mp hl).2] at yes
    simpa only [drawn,Sum.elim_inl,hu] using yes
  · refine ⟨Sum.inr j,?_⟩
    rw [ok.2.2 j] at yes
    exact yes

end UnionLaw
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

theorem position_bound {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (size : (atCenter s x).card = c) :
    avg (fun t => avg (fun a => if goodColumns s x g t a then (1 : ℚ) else 0)) ≤
      offsetCost x c d := by
  let e : Fin c ≃ ↥(atCenter s x) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans size)).symm
  apply Refresh.avg_order
  intro t
  let F := fun (u : Fin c → Column) (v : Fin h → Column) =>
    if Guard (drawn x u (fun j => (d j,v j))) (realize x t) then (1 : ℚ) else 0
  refine le_trans ?_ (Refresh.two_groups (fun i => (e i).val) g (both_inj ok e) F).le
  apply Refresh.avg_order
  intro a
  by_cases hit : goodColumns s x g t a
  · rw [if_pos hit]
    exact (if_pos (guard_draw ok e t a hit)).symm.le
  rw [if_neg hit]
  unfold F
  split <;> norm_num

end UnionLaw
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h : ℕ}

theorem shift_at (x y : Site) (mem : ((y.val : ℤ)-x.val) % 2049 ∈ Witness.offsets) :
    ∃ d : Shift, y = x + siteOf d := by
  refine ⟨⟨_,mem⟩,?_⟩
  apply Fin.ext
  simp only [siteOf,Fin.val_add]
  omega

theorem has_position {s : L → Site} {x : Site} {g : Fin h → L}
    {t : Column} {a : L → Column} (hit : goodColumns s x g t a) :
    ∃ d : Fin h → Shift, positioned s x g d := by
  have locate (j : Fin h) : ∃ d : Shift, s (g j) = x + siteOf d := by
    apply shift_at
    obtain ⟨i,paid⟩ := hit.2.2.1 j
    exact Witness.offset (a := realize (s (g j)) (a (g j))) (b := realize x t)
      (fun e => hit.2.1 j (mem_filter.mpr ⟨mem_univ _,e⟩)) paid
  choose d eq using locate
  exact ⟨d,hit.1,hit.2.1,eq⟩

end UnionLaw
namespace UnionLaw
open Contacts PhysicalRanks
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

def shiftCost (s : L → Site) (x : Site) (g : Fin h → L) (c : ℕ) : ℚ :=
  ∑ d : Fin h → Shift, if positioned s x g d then offsetCost x c d else 0

theorem shiftCost_nonneg (s : L → Site) (x : Site) (g : Fin h → L) (c : ℕ) :
    0 ≤ shiftCost s x g c := by
  apply sum_nonneg
  intro d _
  split
  · exact offsetCost_nonneg _ _ _
  exact le_rfl

theorem shiftCost_bound (s : L → Site) (x : Site) (g : Fin h → L)
    (size : (atCenter s x).card = c) (y : ℚ) (hy : 0 ≤ y) :
    avg (fun t => avg (fun a => if goodColumns s x g t a then y else 0)) ≤
      shiftCost s x g c * y := by
  have base : avg (fun t => avg (fun a => if goodColumns s x g t a then (1 : ℚ) else 0)) ≤
      shiftCost s x g c := by
    by_cases yes : ∃ d : Fin h → Shift, positioned s x g d
    · obtain ⟨d,ok⟩ := yes
      refine (position_bound ok size).trans ?_
      unfold shiftCost
      have one := single_le_sum (f := fun e => if positioned s x g e then offsetCost x c e else 0)
        (s := univ) (fun e _ => by split; exact offsetCost_nonneg _ _ _; exact le_rfl)
        (mem_univ d)
      rwa [if_pos ok] at one
    have off : ∀ t a, ¬ goodColumns s x g t a := fun _ _ hit => yes (has_position hit)
    simp only [off,if_false,avg,sum_const_zero,zero_div]
    exact shiftCost_nonneg s x g c
  have mul := mul_le_mul_of_nonneg_right base hy
  simpa only [avg,div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul] using mul

end UnionLaw
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks Refresh
variable {L V : Type} [Fintype L] [DecidableEq L] [Fintype V] {h : ℕ}

def positionMass (s : V → L → Site) (x : Site) (d : Fin h → Shift) (Y : V → ℚ) :=
  ∑ g : Fin h → L, avg (fun v => if positioned (s v) x g d then Y v else 0)

theorem guarded_mass (s : V → L → Site) (x : Site) (c h : ℕ) (Y : V → ℚ) :
    (∑ g : Fin h → L, avg (fun v => shiftCost (s v) x g c * Y v)) =
      ∑ d : Fin h → Shift, offsetCost x c d * positionMass s x d Y := by
  unfold positionMass shiftCost avg
  simp only [sum_mul,ite_mul,zero_mul]
  have at_g (g : Fin h → L) :
      (∑ v, ∑ d : Fin h → Shift, if positioned (s v) x g d then offsetCost x c d * Y v else 0) /
        (Fintype.card V : ℚ) =
      ∑ d : Fin h → Shift, offsetCost x c d *
        ((∑ v, if positioned (s v) x g d then Y v else 0) / (Fintype.card V : ℚ)) := by
    rw [sum_comm,sum_div]
    simp only [← mul_div_assoc,mul_sum,mul_ite,mul_zero]
  simp only [at_g]
  rw [sum_comm]
  simp only [mul_sum]

theorem offset_charge (s : V → L → Site) (x : Site) (c h : ℕ) (Y : V → ℚ)
    (hy : ∀ v, 0 ≤ Y v) (active : ∀ v, Y v ≠ 0 → (atCenter (s v) x).card = c)
    (cap : ℚ) (paid : ∀ d : Fin h → Shift, positionMass s x d Y ≤ cap) :
    (∑ g : Fin h → L, avg (fun v => avg (fun t => avg (fun a =>
      if goodColumns (s v) x g t a then Y v else 0)))) ≤
      (guardCounts c h : ℚ) / 1020^(1+c+h) * cap := by
  refine le_trans (b := ∑ g : Fin h → L, avg (fun v => shiftCost (s v) x g c * Y v)) ?_ ?_
  · refine sum_le_sum fun g _ => avg_order fun v => ?_
    by_cases e : Y v = 0
    · simp [e,avg]
    exact shiftCost_bound _ _ _ (active v e) _ (hy v)
  rw [guarded_mass,← cost_total x,sum_mul]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (paid d) (offsetCost_nonneg _ _ _)

end UnionLaw
namespace UnionLaw
open Contacts PhysicalRanks Refresh
variable {L V : Type} [Fintype L] [DecidableEq L] [Fintype V]

theorem regroup {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (F : X → I → Y → ℚ) (d : ℚ) :
    avg (fun x => (∑ i, avg (F x i)) / d) =
      (∑ i, avg (fun y => avg (fun x => F x i y))) / d := by
  unfold avg
  rw [← sum_div,div_right_comm]
  apply congrArg (· / d)
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div,div_right_comm,sum_comm,sum_div]

def columnBill (s : V → L → Site) (x : Site) (Y : V → ℚ) :=
  avg (fun t => ∑ n : Fin 5, (∑ g : Fin n.val → L, avg (fun v => avg (fun a =>
    if goodColumns (s v) x g t a then Y v else 0))) / (n.val.factorial : ℚ))

theorem capped_price (s : V → L → Site) (x : Site) (c r : ℕ) (Y : V → ℚ)
    (hy : ∀ v, 0 ≤ Y v) (active : ∀ v, Y v ≠ 0 → (atCenter (s v) x).card = c)
    (K : ℚ) (hk : 0 ≤ K) (base : avg Y ≤ K)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass s x d Y ≤ ((r : ℚ) / 2048)^n.val * K) :
    min (avg Y) (columnBill s x Y) ≤ guardPrice guardCounts c r * K := by
  unfold guardPrice
  have dist (a b : ℚ) : min a b * K = min (a*K) (b*K) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h hk)]
    rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h hk)]
  rw [dist,one_mul]
  refine min_le_min base ?_
  unfold columnBill
  rw [avg_label,sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [regroup (fun t (g : Fin n.val → L) v => avg (fun a =>
    if goodColumns (s v) x g t a then Y v else 0))]
  refine (div_le_div_of_nonneg_right (offset_charge s x c n.val Y hy active _ (paid n))
    (by positivity : (0 : ℚ) ≤ n.val.factorial)).trans_eq ?_
  unfold guardTerm
  rw [← div_div]
  ring

end UnionLaw
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def finalSites (k : Fin 3) (v : Fin q → Tape45 (Event.width k)) :=
  fun l => (paths45 k v l).site 44

def assigned (k : Fin 3) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) (v : Fin q → Tape45 (Event.width k)) :=
  if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then G v else 0

theorem as_columns (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) :
    avg (fun t => guardQuote k (changeColumn k r t) A f G) =
      columnBill (finalSites (q := q) k) ((Event.path k r).site 44) (assigned k A f G) := by
  apply congrArg avg
  funext t
  unfold guardQuote
  rw [target_end]
  refine sum_congr rfl fun n _ => ?_
  refine congrArg (· / (n.val.factorial : ℚ)) (sum_congr rfl fun g _ => ?_)
  apply congrArg avg
  funext v
  apply congrArg avg
  funext a
  have test : Witness.covers
      (fun l => Contacts.Masks.supplies (columns45 k v a l) (realize ((Event.path k r).site 44) t))
      (Witness.home (columns45 k v a) (realize ((Event.path k r).site 44) t)) g =
      goodColumns (finalSites k v) ((Event.path k r).site 44) g t a := rfl
  unfold assigned
  rw [test]
  by_cases ok : goodColumns (finalSites k v) ((Event.path k r).site 44) g t a <;> simp [ok]

theorem mean_bound (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) (c z : ℕ) (K : ℚ) (hk : 0 ≤ K)
    (hg : ∀ v, 0 ≤ G v)
    (active : ∀ v, G v ≠ 0 → (atCenter (finalSites k v) ((Event.path k r).site 44)).card = c)
    (base : plainQuote k A f G ≤ K)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (finalSites k) ((Event.path k r).site 44) d (assigned k A f G) ≤
        ((z : ℚ) / 2048)^n.val * K) :
    meanQuote k r A f G ≤ guardPrice guardCounts c z * K := by
  unfold meanQuote
  rw [as_columns]
  refine capped_price _ _ c z (assigned k A f G) ?_ ?_ K hk base paid
  · intro v
    unfold assigned
    split
    · exact hg _
    exact le_rfl
  intro v hv
  apply active
  intro e
  exact hv (by simp [assigned,e])

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def prior (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) :=
  frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)

theorem final_count (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) (paid : prior P k j b t r M S v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  unfold prior frontWeight at paid
  split at paid
  · next h => exact (h.2.1 (Fin.last 10)).2.1.symm
  exact (paid rfl).elim

end Refresh
namespace UnionLaw
open PhysicalRanks Contacts
variable {I X V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

theorem avg_distribute [Fintype X] (D : Finset I) (w : I → ℚ) (f : I → X → ℚ) :
    avg (fun x => ∑ i ∈ D, w i * f i x) = ∑ i ∈ D, w i * avg (f i) := by
  unfold avg
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,mul_div_assoc]

theorem bill_distribute (s : V → L → Site) (x : Site) (D : Finset I)
    (w : I → ℚ) (F : I → V → ℚ) :
    columnBill s x (fun v => ∑ i ∈ D, w i * F i v) =
      ∑ i ∈ D, w i * columnBill s x (F i) := by
  unfold columnBill
  rw [← avg_distribute D w]
  apply congrArg avg
  funext t
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs =>
    simp only [← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  refine congrArg (· / (n.val.factorial : ℚ)) (sum_congr rfl fun g _ => ?_)
  rw [← avg_distribute D w]
  apply congrArg avg
  funext v
  rw [← avg_distribute D w]
  apply congrArg avg
  funext a
  by_cases h : goodColumns (s v) x g t a <;> simp [h]

end UnionLaw
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks
variable {I V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

def cappedBill (s : V → L → Site) (x : Site) (F : V → ℚ) :=
  min (avg F) (columnBill s x F)

theorem joint_bill (s : V → L → Site) (x : Site) (D : Finset I)
    (w : I → ℚ) (F : I → V → ℚ) (C : I → ℚ)
    (hw : ∀ i ∈ D, 0 ≤ w i)
    (bound : ∀ i ∈ D, C i ≤ cappedBill s x (F i)) :
    (∑ i ∈ D, w i * C i) ≤ cappedBill s x (fun v => ∑ i ∈ D, w i * F i v) := by
  unfold cappedBill
  rw [avg_distribute,bill_distribute]
  refine le_min (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_)
  · exact mul_le_mul_of_nonneg_left ((bound i hi).trans (min_le_left _ _)) (hw i hi)
  exact mul_le_mul_of_nonneg_left ((bound i hi).trans (min_le_right _ _)) (hw i hi)

theorem joint_unit (s : V → L → Site) (x : Site) (D : Finset I)
    (F : I → V → ℚ) (C : I → ℚ) (bound : ∀ i ∈ D, C i ≤ cappedBill s x (F i)) :
    (∑ i ∈ D, C i) ≤ cappedBill s x (fun v => ∑ i ∈ D, F i v) := by
  simpa only [one_mul] using joint_bill s x D (fun _ => 1) F C (fun _ _ => zero_le_one) bound

end UnionLaw
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def massPlan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let D := ordinaryDates j M
  let w := Event.path k r
  ∑ m ∈ plans w D j T, pickCost D K T m *
    ∑ f ∈ legalLabels q (footprint w D m),
      assigned k (footprint w D m) f (prior P k j b t r M S) v

theorem joint_plan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    meanPlan P k j b t r M S K T ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (massPlan P k j b t r M S K T) := by
  let D := ordinaryDates j M
  let w := Event.path k r
  let G := prior P k j b t r M S
  let A := fun m : D → Pick => footprint w D m
  unfold meanPlan
  dsimp only
  simp only [← mul_sum]
  refine joint_bill (finalSites k) (w.site 44) (plans w D j T) (pickCost D K T)
    (fun m v => ∑ f ∈ legalLabels q (A m), assigned k (A m) f G v)
    (fun m => ∑ f ∈ legalLabels q (A m), meanQuote k r (A m) f G)
    (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) ?_
  intro m _
  refine joint_unit _ _ (legalLabels q (A m)) (fun f => assigned k (A m) f G)
    (fun f => meanQuote k r (A m) f G) ?_
  intro f _
  unfold meanQuote
  rw [as_columns]
  exact le_rfl

def massAll (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :=
  ∑ M, massPlan P k j b t r M S K T v

theorem joint_all (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    (∑ M, meanPlan P k j b t r M S K T) ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (massAll P k j b t r S K T) :=
  joint_unit _ _ univ (fun M => massPlan P k j b t r M S K T)
    _ (fun M _ => joint_plan P k j b t r M S K T)

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem mass_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    0 ≤ massAll P k j b t r S K T v := by
  unfold massAll massPlan
  dsimp only
  refine sum_nonneg fun M _ => sum_nonneg fun m _ => mul_nonneg ?_ (sum_nonneg fun f _ => ?_)
  · exact prod_nonneg fun _ _ => pricePick_nonneg _ _ _
  unfold assigned
  split
  · exact frontWeight_nonneg _ _ _ _ _ _ _ _ _ _
  exact le_rfl

theorem mass_count (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) (paid : massAll P k j b t r S K T v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  by_contra bad
  have no (M : Fin 11 → Miss) : prior P k j b t r M S v = 0 :=
    Classical.byContradiction fun h => bad (final_count P k j b t r M S v h)
  apply paid
  simp only [massAll,massPlan,assigned,no,ite_self,sum_const_zero,mul_zero]

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
