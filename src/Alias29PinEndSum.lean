import Alias29PinEndPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
section
variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def pool (p : X → Path) (w : Path) (S : Finset X) (r : Run) :=
  S.filter fun x => Models8 (p x) w r
def bandBox (p : X → Path) (w : Path) (S : Finset X) (r : Run) : Option Pin → Finset (X × Column)
  | none => pool p w S r ×ˢ univ
  | some e => (S ×ˢ univ).filter fun x => extendedSite (p x.1) x.2 e.1 = e.2
def bandCost (u : ℕ) (g : Status) (r : Run) : Option Pin → ℚ
  | none => ordinaryFee u g r
  | some e => startPin u 9 (min e.1 44) g
def bandValid (g : Status) (r : Run) (o : Option Pin) :=
  r.valid8 ∧ (r.atSlot 0).central=g.live ∧ ∀ e, o=some e → r=.dark ∧ 36≤e.1
theorem priceBand (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) {r : Run} {o : Option Pin} (v : bandValid g r o) :
    ((bandBox p w S r o).card:ℚ) ≤ (M*bandCost u g r o)*1020 := by
  cases o with
  | none =>
    rw [bandBox,card_product,card_univ,cardColumn,Nat.cast_mul,bandCost]
    have z : ((pool p w S r).card:ℚ) ≤ M*ordinaryFee u g r :=
      ordinaryCount hu hw old (filter_subset _ _) v.1 v.2.1 (fun _ hx => (mem_filter.mp hx).2)
    rw [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  | some e =>
    rw [bandBox,bandCost,←sum_boole, sum_product,sum_comm]
    have h (c : Column) :
        (((S.filter fun x => extendedSite (p x) c e.1=e.2).card):ℚ) ≤ M * startPin u 9 (min e.1 44) g :=
      endMark hw old (filter_subset _ _) (v.2.2 e rfl).2 (c:=c) (fun _ hx _ hy =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    simp only [sum_boole]
    refine (sum_le_sum (fun c _ => h c)).trans ?_
    rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms priceBand
end

section
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def combineBox (h : H) (B : H → Finset (X × Column)) (A : Column → Finset (X × Column))
    (b : Column) := Fintype.piFinset fun j => if j=h then A b else B j
theorem combineCount {h : H} {B : H → Finset (X × Column)} {A : Column → Finset (X × Column)}
    {a : ℚ} {f : H → ℚ} (one : (∑ b, ((A b).card:ℚ)) ≤ a)
    (more : ∀ j, j ≠ h → ((B j).card:ℚ) ≤ f j) :
    (∑ b, ((combineBox h B A b).card:ℚ)) ≤ a * ∏ j ∈ univ.erase h, f j := by
  have e (b : Column) : ((combineBox h B A b).card:ℚ) =
      ((A b).card:ℚ) * ∏ j ∈ univ.erase h, ((B j).card:ℚ) := by
    rw [combineBox,Fintype.card_piFinset,Nat.cast_prod,←mul_prod_erase _ _ (mem_univ h),if_pos rfl]
    congr 1
    exact prod_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1]
  simp_rw [e]
  rw [←sum_mul]
  exact mul_le_mul one (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun j hj => more j (mem_erase.mp hj).1)) (by positivity)
      ((sum_nonneg (fun _ _ => Nat.cast_nonneg _)).trans one)
#print axioms combineCount
end

section
variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def testBox (p : X → Path) (w : Path) (S : Finset X) (b : Column) :=
  (S ×ˢ (univ : Finset Column)).filter fun x =>
    GuardT (realize ((p x.1).site 44) x.2) (realize (w.site 44) b)
theorem testSum :
    (∑ b, ((testBox p w S b).card:ℚ)) = ∑ x ∈ S, (tBill ((p x).site 44) (w.site 44):ℚ) := by
  simp only [testBox,←sum_boole,sum_product]
  rw [sum_comm]
  simp only [tBill,terminalCharge,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem testCenter (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) {r : Run} (v : bandValid g r none) :
    (∑ b, ((testBox p w (pool p w S r) b).card:ℚ)) ≤
        M * ordinaryFee u g r * (4*34070) := by
  rw [testSum]
  have z : ((pool p w S r).card:ℚ) ≤ M*ordinaryFee u g r :=
    ordinaryCount hu hw old (filter_subset _ _) v.1 v.2.1 (fun _ hx => (mem_filter.mp hx).2)
  have q (x : X) : (tBill ((p x).site 44) (w.site 44):ℚ) ≤ 4*34070 := by
    exact_mod_cast PhysicalRanks.terminalRate ((p x).site 44) (w.site 44)
  refine (sum_le_sum (fun x _ => q x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right z (by positivity)
#print axioms testCenter
end

section
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def guardFee (u : ℕ) (g : Status) (r : Run) :=
  if r=.dark then startPin u 9 44 g * (12*34070) else ordinaryFee u g r * (4*34070)
def windowAssigned (p : X → Path) (w : Path) (S : H → Finset X) (r : H → Run)
    (o : H → Option Pin) (h : H) :=
  combineBox h (fun j => bandBox p w (S j) (r j) (o j)) (testBox p w (pool p w (S h) (r h)))
theorem chargeAssigned (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {r : H → Run} {o : H → Option Pin} (v : ∀ j, bandValid (g j) (r j) (o j))
    {h : H} (free : o h=none) :
    (∑ b, ((windowAssigned p w S r o h b).card:ℚ)) ≤
      M h * guardFee u (g h) (r h) * ∏ j ∈ univ.erase h, M j * bandCost u (g j) (r j) (o j)*1020 := by
  refine combineCount ?_ (fun j _ => priceBand hu hw (old j) (v j))
  rw [guardFee]
  split
  · rename_i e
    rw [e,testSum,←mul_assoc]
    apply payFresh hw (old h) (filter_subset _ _)
    intro x hx q
    have z : Models8 (p x) w .dark := (mem_filter.mp hx).2
    have t := carry (p x) w 36 7
    rw [z.2 7 (by decide), (sameCenter (p x) w 36 8).mpr q] at t
    contradiction
  · rw [←mul_assoc]
    exact testCenter hu hw (old h) (free ▸ v h)
#print axioms chargeAssigned
end

variable {X H I : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
structure EndPlan (H : Type) where
  run : H → Run
  marks : H → Option Pin
  guard : H
def EndPlan.fits (t : EndPlan H) (g : H → Status) :=
  (∀ j, bandValid (g j) (t.run j) (t.marks j)) ∧ t.marks t.guard=none
def EndPlan.fee (t : EndPlan H) (u : ℕ) (g : H → Status) :=
  guardFee u (g t.guard) (t.run t.guard) *
    ∏ j ∈ univ.erase t.guard, (bandCost u (g j) (t.run j) (t.marks j)*1020)
def EndPlan.box (t : EndPlan H) (p : X → Path) (w : Path) (S : H → Finset X) :=
  windowAssigned p w S t.run t.marks t.guard
theorem sumEnd (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (A : Finset I) (t : I → EndPlan H) (ok : ∀ i ∈ A, (t i).fits g)
    (T : Column → Finset (H → X × Column))
    (dom : ∀ b, ∀ x ∈ T b, ∃ i ∈ A, x ∈ (t i).box p w S b) :
    (∑ b, ((T b).card:ℚ)) ≤ (∏ j, M j) * ∑ i ∈ A, (t i).fee u g := by
  have cover (b : Column) : ((T b).card:ℚ) ≤ ∑ i ∈ A, (((t i).box p w S b).card:ℚ) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => (t i).box p w S b))
    exact fun x hx => mem_biUnion.mpr (dom b x hx)
  refine (sum_le_sum (fun b _ => cover b)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := ok i hi
  refine (chargeAssigned hu hw old h.1 h.2).trans ?_
  rw [EndPlan.fee,←mul_prod_erase _ M (mem_univ (t i).guard)]
  simp_rw [mul_assoc,prod_mul_distrib]
  exact le_of_eq (by ring)
#print axioms sumEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
