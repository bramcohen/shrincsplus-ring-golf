import Alias29ContactsLinearity
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Terms where
  m : ℚ
  d : ℚ
  x : ℚ
  hm : 0 ≤ m
  hd : 0 ≤ d
  hx : 0 ≤ x

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {u : ℕ}
  (p : X → Path) (key : X → Fin u) (v : Word44) (U : (H → X) → Terms)

def value (a : H → X) (b i : ℕ) :=
  balance (p ∘ a) v (U a).m (U a).d (U a).x b i
def firstPart (b : Fin 11) (i : ℕ) (a : H → X) (z : H → Fin (radix b.val)) :=
  primary (p ∘ a) v b i z (U a).m (U a).d (U a).x
def extraPart (b : Fin 11) (i : ℕ) (a : H → X) (z : H → Fin (radix b.val)) :=
  vacantDebit (p ∘ a) v b i z (U a).m (U a).d (U a).x

omit [DecidableEq X] in
theorem exactBill (a : H → X) (b : Fin 11) (i : ℕ) :
    value p v U a b.val i =
      (∑ z, (firstPart p v U b i a z + extraPart p v U b i a z)) /
        (radix b.val:ℚ)^Fintype.card H := by
  simp only [firstPart,extraPart,divideExpense]
  exact stripSplit b _

def Good (b : ℕ) (F : Next) := ∀ {g : H → Stage} (o : Overlay b g)
    (S : H → Finset X) (M : H → ℚ),
    (∀ j, History p key (fromRoute v) (S j) b (M j) (g j)) →
    ∀ i, i ≤ 65 →
    ∑ a ∈ Fintype.piFinset S, value p v U a b i ≤ (∏ j, M j)*F o.count i

def Step (H : Type) [Fintype H] (u b : ℕ) (F G : Next) :=
  ∀ {g : H → Stage} (o : Overlay b g) (i : ℕ), i ≤ 65 →
  ∃ tag, validTag o.count.k tag ∧ blockSum u b (Fintype.card H) o.count tag G i ≤ F o.count i

variable {p key v U}
theorem propagate (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u) (hq : Fintype.card H ≤ 28)
    (b : Fin 11) {F G : Next} (nz : ∀ s j, 0 ≤ G s j)
    (price : Step H u b.val F G) (futureGood : Good p key v U (b.val+1) G) :
    Good p key v U b.val F := by
  intro g o S M old i hi
  obtain ⟨tag,ht,cost⟩ := price o i hi
  have q := Mode.splitPhysical hu hw (fun _ x _ => hp x) b.isLt old o tag
    (firstPart p v U b i) (by
      intro a z
      rw [firstPart,primary];split
      · exact le_rfl
      exact debitPos _ _ _ _ _ (U a).hm (U a).hd (U a).hx)
    (ordinaryPay b.val o.count.k i G) (fun s h t n flags => opNonneg G nz _ _ _ s h t n flags)
  have aux (r : H → Run) (T : H → Finset X) (N : H → ℚ)
      (sub : ∀ j, T j ⊆ S j)
      (m : ∀ j, ∀ x ∈ T j, Models (p x) (fromRoute v) (4*b.val) (r j))
      (l : H → Stage) (o' : Overlay (b.val+1) l)
      (hist : ∀ j, History p key (fromRoute v) (T j) (b.val+1) (N j) (l j))
      (z : H → Fin (radix b.val)) (a : H → X) (ha : a ∈ Fintype.piFinset T) :
      firstPart p v U b i a z ≤ ordinaryPay b.val o.count.k i
        (fun _ => value p v U a (b.val+1)) o'.count (hit true r) (moving r).card
        (Frame.outcome b.val r z) (Frame.vacant r) ∧
      extraPart p v U b i a z ≤ extraPay b.val o.count.k
        (fun _ => value p v U a (b.val+1)) o'.count (moving r).card
        (Frame.outcome b.val r z) (Frame.vacant r) := by
    have e := Fintype.mem_piFinset.mp ha
    have t := fun j => m j (a j) (e j)
    have k := fun j => (old j).1 (a j) (sub j (e j))
    have endAt := liveCount (p ∘ a) (fromRoute v) o' (fun j => (hist j).1 (a j) (e j))
    exact ⟨payFirst (p ∘ a) v b i z o o'.count (U a).hm (U a).hd (U a).hx t k endAt,
      payExtra (p ∘ a) v b i z o o'.count (U a).hm (U a).hd (U a).hx t k endAt⟩
  have h := q (by
      intro r T N sub _ m l o' hist z
      exact (sum_le_sum (fun a ha => (aux r T N sub m l o' hist z a ha).1)).trans
        (linearOp (p:=fun a => value p v U a (b.val+1)) (futureGood o' T N hist) _ _ _ _ _ _ _))
    (extraPart p v U b i) (by
      intro a z
      rw [extraPart,vacantDebit];split
      · exact debitPos _ _ _ _ _ (U a).hm (U a).hd (U a).hx
      exact le_rfl)
    (extraPay b.val o.count.k G) (fun s t n flags => xpNonneg G nz _ _ s t n flags)
    (by
      intro r T N sub _ m l o' hist z
      exact (sum_le_sum (fun a ha => (aux r T N sub m l o' hist z a ha).2)).trans
        (linearXp (p:=fun a => value p v U a (b.val+1)) (futureGood o' T N hist) _ _ _ _ _))
  simp_rw [exactBill p v U _ b i]
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right h (by positivity : (0:ℚ) ≤ (radix b.val:ℚ)^Fintype.card H)).trans ?_
  rw [mul_div_assoc,aggregate o hu b.isLt hq ht]
  exact mul_le_mul_of_nonneg_left cost (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j)))


theorem allBlocks (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (hp : ∀ a, ((p a).site 0).val < u) (hq : Fintype.card H ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1))) (last : Good p key v U 11 (F 11))
    (b : ℕ) (hb : b ≤ 11) : Good p key v U b (F b) := by
  induction hb using Nat.decreasingInduction with
  | self => exact last
  | of_succ i h ih =>
    exact propagate hu hw hp hq ⟨i,h⟩ (nz _ h) (price i h) ih
#print axioms allBlocks
end
end Short2755.Primary.RootGame.Alias29.Reentry
