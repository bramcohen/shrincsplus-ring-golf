import Uniform2754HighSourceDescription
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace Wide

def sample (x : Ticket) : Fin 64 × Bits 46 × Ranks :=
  (x.1.1,(fun i => Event.turn x i.val),x.2)

theorem sampleInj : Function.Injective sample := by
  intro x y e
  simp only [sample,Prod.mk.injEq] at e
  obtain ⟨o,d,r⟩ := e
  refine Prod.ext (Prod.ext o (Fin.ext ?_)) r
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i < 46
  · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
    exact congrFun d ⟨i,z⟩
  have a := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 46 ≤ i)
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.1.2.isLt a),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.1.2.isLt a)]

def draw : Ticket ≃ Fin 64 × Bits 46 × Ranks :=
  Equiv.ofBijective sample ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sampleInj,by simp [Bits,_root_.Alias29.Digest.Ticket,_root_.Alias29.Digest.Route]⟩)

variable {n t : ℕ}
def replace (x : Ticket) (a : ℕ) (b : Bits n) : Ticket :=
  draw.symm ((draw x).1,
    (fun i => if h : a ≤ i.val ∧ i.val < a+n then b ⟨i.val-a,by omega⟩ else (draw x).2.1 i),
    (draw x).2.2)

theorem owner (x : Ticket) (a : ℕ) (b : Bits n) :
    (replace x a b).1.1=x.1.1 := by
  change (draw (replace x a b)).1 = (draw x).1
  rw [replace,Equiv.apply_symm_apply]

theorem ranks (x : Ticket) (a : ℕ) (b : Bits n) : (replace x a b).2=x.2 := by
  change (draw (replace x a b)).2.2 = (draw x).2.2
  rw [replace,Equiv.apply_symm_apply]

theorem before (x : Ticket) (a : ℕ) (b : Bits n) (hi : t<a) (h : t<46) :
    Event.turn (replace x a b) t=Event.turn x t := by
  change (draw (replace x a b)).2.1 ⟨t,h⟩=(draw x).2.1 ⟨t,h⟩
  simp only [replace,Equiv.apply_symm_apply,dif_neg (show ¬(a≤t ∧ t<a+n) by omega)]

theorem start (k : Fin 3) (x : Ticket) (a : ℕ) (b : Bits n) (hi : t≤a) (h : t≤46) :
    (Event.path k (replace x a b)).site t=(Event.path k x).site t := by
  induction t with
  | zero =>
    apply Fin.ext
    change (replace x a b).1.1.val % Event.width k = x.1.1.val % Event.width k
    rw [owner]
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega) (by omega)]
    exact congrArg _ (before x a b (by omega : t<a) (by omega))

theorem extract (k : Fin 3) (x : Ticket) (a : ℕ) (b : Bits n) (hi : a+n≤46) :
    read (Event.path k (replace x a b)) a n=b := by
  funext i
  change (draw (replace x a b)).2.1 ⟨a+i.val,by omega⟩=b i
  simp only [replace,Equiv.apply_symm_apply,
    dif_pos (show a≤a+i.val ∧ a+i.val<a+n by omega),Nat.add_sub_cancel_left]

set_option linter.constructorNameAsVariable false in
theorem pointCount (k : Fin 3) {a : ℕ} (hi : a+n≤46) (bound : n≤11)
    (s : Site) (H : Ticket → Prop) (stable : ∀ x (b : Bits n), H x → H (replace x a b)) :
    (univ.filter (fun x => H x ∧ (Event.path k x).site (a+n)=s)).card * 2^n ≤
      (univ.filter H).card := by
  rw [←bitCount n,←card_univ,←card_product]
  apply card_le_card_of_injOn (fun z => replace z.1 a z.2)
  · intro z hz
    simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,and_true] at hz ⊢
    exact stable _ _ hz.1
  intro x hx y hy e
  change replace x.1 a x.2=replace y.1 a y.2 at e
  simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,and_true] at hx hy
  have same : (Event.path k x.1).site a=(Event.path k y.1).site a := by
    rw [←start k x.1 a x.2 le_rfl (by omega),←start k y.1 a y.2 le_rfl (by omega),e]
  have endEq : (Event.path k x.1).site (a+n)=(Event.path k y.1).site (a+n) :=
    hx.2.trans hy.2.symm
  have sameBits : read (Event.path k x.1) a n = read (Event.path k y.1) a n := by
    apply faithful
    have m := congrArg Fin.val endEq
    rw [position,position,same] at m
    have h := small n (read (Event.path k x.1) a n)
    have g := small n (read (Event.path k y.1) a n)
    have z := Nat.pow_le_pow_right (by decide : 0<2) bound
    norm_num at z
    omega
  refine Prod.ext (draw.injective ?_) ?_
  · have q := congrArg draw e
    simp only [replace,Equiv.apply_symm_apply,Prod.mk.injEq] at q
    refine Prod.ext q.1 (Prod.ext ?_ q.2.2)
    funext i
    by_cases p : a ≤ i.val ∧ i.val<a+n
    · have t := congrFun sameBits ⟨i.val-a,by omega⟩
      simp only [read,Nat.add_sub_of_le p.1] at t
      exact t
    simpa only [dif_neg p] using congrFun q.2.1 i
  rw [←extract k x.1 a x.2 hi,←extract k y.1 a y.2 hi,e]
#print axioms pointCount
end Wide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
