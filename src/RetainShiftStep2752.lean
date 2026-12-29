import RetainShiftSquare2752

namespace RetainShiftPack2752
open WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmPass2752 WarmForward2752
open WarmFeedBudget2752 (Bound small)
open WarmAction2752 (Plan)
open WarmExtent2752 (Fits)
open RetainRearFields2752 (mode root)
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Plans := Fin 4 → Bool → Plan

structure Packed (D a w : Nat) (E : Rows) : Prop where
  bounded : Bound B a E
  small : a < 16384
  supported : ∀ n, Fits false n (E n)
  exactWord : w = eval (box D) E D

theorem start (D : Nat) : Packed D 1024 1 unit := by
  exact ⟨fun n => WarmBound2752.one _ _ n (Nat.le_refl _), by decide,
    fun n => WarmExtent2752.singleton, (WarmCompose2752.unit_eval _ (by simp [size,box]) D).symm⟩

def ready (q z l D : Nat) (big : Bool) (p : Plans) (i : Fin 4) :=
  let fs := fees q i.val
  let r := root q z i.val l
  let x := mode q big
  covered (box D) x D fs (p i true) r &&
    covered (box D) (ordinary x) D fs (p i false) r

def combine (q z l D : Nat) (big : Bool) (p : Plans) (i : Fin 4) (w : Nat) :=
  let fs := fees q i.val
  let r := root q z i.val l
  let x := mode q big
  WarmRead2752.product (box D) D w (fetch D x fs (p i true) r)
    (fetch D (ordinary x) fs (p i false) r)

theorem step {q z l D w a b : Nat} {big : Bool} {p : Plans} {i : Fin 4} {E : Rows}
    (hq : q ≤ 28) (mass : checkMass i.val a b = true)
    (ok : ready q z l D big p i = true) (base : Packed D a w E) :
    Packed D b (combine q z l D big p i w) (RetainRearFields2752.slot q z 4 l big i E) := by
  let fs := fees q i.val
  let r := root q z i.val l
  let x := mode q big
  have h := budget mass q
  have hr : r ≤ 512 := WarmCaps2752.invoice_le ..
  have lo : 12 ≤ x.pad := by cases big <;> simp [x,mode] <;> omega
  have hi : x.pad ≤ 194 := by cases big <;> simp [x,mode] <;> omega
  have run := WarmFeedBudget2752.feed_bound (x := x) hi base.bounded h.sum
    (show (WarmFeedBudget2752.run B fs a).2 = true by unfold fs; rw [h.full])
  rw [h.full] at run
  have bounded : Bound B b (WarmFeed2752.out x E fs r) := fun n => run.2 n r
  change Packed D b _ (WarmCook2752.cook x E 521 fs r)
  rw [WarmCook2752.depth _ _ _ _ (positive _ _) (length _ _) hr]
  refine ⟨bounded,h.small,?_,?_⟩
  · have hf : ∀ f ∈ fs, WarmExtent2752.Allowed false f := fun _ _ ha => by cases ha
    exact fun n => WarmShare2752.within (x := x) hf base.supported n r
  · obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp ok
    change WarmRead2752.product (box D) D w (fetch D x fs (p i true) r)
      (fetch D (ordinary x) fs (p i false) r) = _
    rw [base.exactWord, fetch_eq h lo hi hr ht, fetch_eq (x := ordinary x) h lo hi hr hf]
    exact WarmRead2752.product_eq x r (by simp [size,box])
      (fun _ _ => ⟨Nat.lt_succ_self _,Or.inl (by simp [box])⟩)
      (fun n _ => base.supported n) (small (b := 21) base.bounded base.small rfl)
      (small (b := 21) bounded h.small rfl)

end RetainShiftPack2752
