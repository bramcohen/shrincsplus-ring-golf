import Alias29ContactsEmpty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

/-- Revenue can depend on survivors, admitted target count, and all slot masks. -/
abbrev Reward := ℕ → ℕ → (ℕ → Prop) → ℚ
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
  (f : Frame g) (s b v : ℕ)

def activeBill (b : ℕ) (l : H → List Atom) (V : Reward) :=
  ∑ x : Assignment b l, (mult b l x:ℚ) *
    V (continuing b l x) (population b l x) (fun d => Paths.keep b l d x)

def rawBill (r : H → Run) (z : H → Fin (radix b)) (V : Reward) :=
  (copies r v:ℚ) * V (Reentry.survivors r) (outcome b r z) (vacant r)

theorem billEq (i : f.Pick s) (z : H → Fin (radix b)) (V : Reward) :
    rawBill b v (f.emit s i) z V =
    16^Fintype.card f.Rest *
      let x := f.ticket s b v (i,fun j => z j.val)
      (mult b (f.atoms s v) x:ℚ) * V (continuing b (f.atoms s v) x)
        (population b (f.atoms s v) x) (fun d => Paths.keep b (f.atoms s v) d x) := by
  rw [rawBill,f.productMass s b v i (fun j => z j.val),f.countNext s b v i (fun j => z j.val),
    f.populationEq s b v i z,f.sameMark s i b v (fun j => z j.val),Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  dsimp only
  rw [mul_comm _ (16^Fintype.card f.Rest),mul_assoc]

def ranks : (H → Fin (radix b)) ≃ (f.Act → Fin (radix b)) × (f.Rest → Fin (radix b)) :=
  Equiv.piEquivPiSubtypeProd (fun j => j ∈ f.active) (fun _ => Fin (radix b))

theorem forget (F : (f.Act → Fin (radix b)) → ℚ) :
    (∑ z : H → Fin (radix b), F (fun j => z j.val)) =
    (radix b:ℚ)^Fintype.card f.Rest * ∑ y, F y := by
  rw [← (f.ranks b).symm.sum_comp (fun z => F (fun j => z j.val)),Fintype.sum_prod_type,
    mul_sum]
  apply sum_congr rfl
  intro y _
  have e (x : f.Rest → Fin (radix b)) :
      (fun j : f.Act => (f.ranks b).symm (y,x) j.val) = y :=
    congrArg Prod.fst ((f.ranks b).apply_symm_apply (y,x))
  simp only [e,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

theorem rawCollapse (V : Reward) :
    (∑ i : f.Pick s, ∑ z, rawBill b v (f.emit s i) z V) =
    (16*(radix b:ℚ))^Fintype.card f.Rest * activeBill b (f.atoms s v) V := by
  rw [activeBill,←(f.ticket s b v).sum_comp,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [f.billEq s b v i,←mul_sum]
  let F (z : f.Act → Fin (radix b)) :=
    let x := f.ticket s b v (i,z)
    (mult b (f.atoms s v) x:ℚ) * V (continuing b (f.atoms s v) x)
      (population b (f.atoms s v) x) (fun d => Paths.keep b (f.atoms s v) d x)
  rw [mul_pow,mul_assoc]
  exact congrArg (fun a => 16^Fintype.card f.Rest*a) (f.forget b F)

def splitCharge (detail : Bool) (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → Reward) :=
  adjusted detail r * V (hit detail r) (Reentry.survivors r) (outcome b r z) (vacant r)

theorem detailedCharge (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → Reward) :
    splitCharge b true r z V =
      rawBill b 0 r z (V 0) + (rawBill b 2 r z (V 1) - rawBill b 0 r z (V 1))/2 := by
  by_cases t : hasWide r <;> simp [splitCharge,rawBill,adjusted,hit,t,blankCopies] <;> ring

def combo (b : ℕ) (l : ℕ → H → List Atom) (detail : Bool) (V : ℕ → Reward) :=
  if detail then activeBill b (l 0) (V 0) +
      (activeBill b (l 2) (V 1) - activeBill b (l 0) (V 1))/2
  else activeBill b (l 2) (V 0)

theorem collapse (detail : Bool) (V : ℕ → Reward) :
    (∑ i : f.Pick s, ∑ z, splitCharge b detail (f.emit s i) z V) =
      (16*(radix b:ℚ))^Fintype.card f.Rest * combo b (f.atoms s) detail V := by
  cases detail
  · exact f.rawCollapse s b 2 (V 0)
  simp only [detailedCharge,sum_add_distrib,←sum_div,sum_sub_distrib,
    rawCollapse,combo,if_true]
  ring

theorem grouped (u : ℕ) (o : Overlay b g) (detail : Bool) (V : ℕ → Reward) :
    (∑ i : f.Pick s, ∑ z, let r := f.emit s i
      coefficient u o detail r * V (hit detail r) (Reentry.survivors r) (outcome b r z) (vacant r)) =
    f.selection b u o * ((16*(radix b:ℚ))^Fintype.card f.Rest / 16^Fintype.card H) *
      combo b (f.atoms s) detail V := by
  calc
    _ = (f.selection b u o / 16^Fintype.card H) *
        (∑ i : f.Pick s, ∑ z, splitCharge b detail (f.emit s i) z V) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      dsimp only
      rw [coefficient,f.priceEq,splitCharge]
      ring
    _ = _ := by rw [collapse];ring
#print axioms grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
