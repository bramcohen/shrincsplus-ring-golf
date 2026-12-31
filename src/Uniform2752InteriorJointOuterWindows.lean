import Uniform2752InteriorJointRootWindow
import Uniform2752InteriorBandEarlySel
import Uniform2752InteriorBandEndRate

/-! JointOuterWindows2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates EndTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
theorem twoOffsets (n : Nat) (g : Nat → Nat) (h : 2 ≤ n) :
    (List.range n).map g = g 0 :: g 1 :: ((List.range n).map g).drop 2 := by
  calc
    _ = (((List.range n).map g).take 2) ++ ((List.range n).map g).drop 2 := (List.take_append_drop ..).symm
    _ = _ := by
      have e : ((List.range n).map g).take 2 = [g 0,g 1] := by
        apply List.ext_getElem (by simp [Nat.min_eq_left h])
        intro i _ hi
        simp at hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl|rfl <;> simp
      rw [e]
      rfl
#print axioms twoOffsets

variable {ι : Type} [Fintype ι] {L : Layout ι} {t : Slot}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)}

def slotSite (K : Consts) (I : Inputs) (v : List (List ℕ)) (t : Slot) (f : Fin 8) (s : ℕ) :=
  site K I (v.take t.val) s (t.val/4) f.val false

theorem beforeSlot (h : Cert K P I v) (pos : Positive K I)
    (first : L.first.val = I.j) (pre : t.val < I.j) (f : Fin 8)
    {D O : ι} (distinct : D ≠ O)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (empty : L.markers t = ∅) (p : ι → ℚ) (nn : ∀ x, 0 ≤ p x)
    (even : 2 * (K.alpha/2) = K.alpha) (hd : 0 < K.unit) (hc : 0 < K.cost)
    (cd : L.cost t p {D} ≤ (slotSite K I v t f t.val : ℚ) / K.unit)
    (co : L.cost t p {O} ≤ (slotSite K I v t f (t.val+1) : ℚ) / K.unit)
    (ad : (((entry K P I (v.take t.val) t.val f.val).1.getD 0 0 : ℕ) : ℚ) / K.alpha ≤ L.donor D)
    (ao : (((entry K P I (v.take t.val) t.val f.val).1.getD 1 0 : ℕ) : ℚ) / K.alpha ≤ L.donor O)
    (J : Finset ι) :
    ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, p s / 2048 ≤
      ((readSlot K P I t f).fee : ℚ) / K.cost * ∏ x ∈ J, L.donor x := by
  have ne : t ≠ L.first := by intro eq; subst t; omega
  have e : entry K P I (v.take t.val) t.val f.val =
      firstTwo K [slotSite K I v t f t.val, slotSite K I v t f (t.val+1)] := by
    simp only [entry,window,if_neg pre.ne,if_pos pre,show t.val+2-t.val=2 by omega]
    rfl
  rw [e] at ad ao
  unfold readSlot
  rw [h.charge t.isLt f.isLt,e]
  exact L.early_sel ne distinct d o empty p nn even pos.alpha hd hc _ _
    (live_next pos (v.take t.val) t.val (t.val/4) f.val) cd co ad ao J

theorem afterSlot (h : Cert K P I v) (pos : Positive K I) (f : Fin 8)
    (late : 36 ≤ t.val) (post : I.j < t.val) (hd : 0 < K.unit) (hc : 0 < K.cost) :
    let tail := (window K I (v.take t.val) t.val f.val).drop 2
    0 < vmax tail ∧
      (slotSite K I v t f t.val : ℚ)/K.unit + (slotSite K I v t f (t.val+1) : ℚ)/K.unit +
        fee (44-t.val) (vmax tail / (K.unit:ℚ)) ≤ ((readSlot K P I t f).fee : ℚ)/K.cost := by
  intro tail
  have hr : 0 < vmax tail := by
    refine lt_of_lt_of_le ?_ (tail_site K I (v.take t.val) t.val f.val 0 post.le (by decide) (by omega))
    apply Nat.pos_of_ne_zero
    rw [pos.live]
    have big := Nat.mul_le_mul pos.u (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 10 ≤ t.val+2+0 by omega))
    exact lt_of_lt_of_le (by decide : 1024 < 2*2^10) big
  refine ⟨hr,?_⟩
  have e : window K I (v.take t.val) t.val f.val =
      slotSite K I v t f t.val :: slotSite K I v t f (t.val+1) :: tail := by
    unfold tail window
    dsimp only
    apply twoOffsets
    rw [if_neg (not_lt.mpr post.le)]
    omega
  unfold readSlot
  rw [h.charge t.isLt f.isLt,entry,if_neg post.ne']
  dsimp only
  rw [if_neg (not_lt.mpr post.le),if_neg (show ¬ t.val ≤ 35 by omega),e]
  exact late_price K hd hc t.val _ _ tail hr

#print axioms beforeSlot
#print axioms afterSlot
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
