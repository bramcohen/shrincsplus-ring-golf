import Mathlib.Data.Fin.Tuple.Basic

/-!
# Split mixed-radix codecs (generic part of the 2,752-byte wire)

Statement.

* `Split α` is a bijection `α ≃ Fin lowR × Fin highR`, given by `enc`, `dec` and
  the two inverse laws. The first coordinate is the value's digit in the low strip,
  the second its digit in the high strip.
* `Split.field w h : Split (Fin (2^w * h))`: low digit `v % 2^w`, high digit `v / 2^w`
  (`field_low`, `field_high`). `Split.lowOnly w : Split (Fin (2^w))` has high radix 1,
  `Split.highOnly h : Split (Fin h)` has low radix 1.
* `Split.prod A B : Split (α × β)` has radices `A.lowR * B.lowR` and `A.highR * B.highR`;
  its low digit is `a_low + A.lowR * b_low` and its high digit `a_high + A.highR * b_high`
  (`prod_low`, `prod_high`): the first component is least significant in both strips.
* `Split.pi C : Split ((i : Fin n) → β i)` is the iterated product with component 0 least
  significant; `pi_lowR`, `pi_highR` give its radices as `List.ofFn` products.
* `Split.map e A : Split β` transports along `e : α ≃ β`.
* `refPack L vs` is the list reference: for layout pairs `(w, h)` and values `v`, field zero
  least significant, low = `v₀ % 2^w₀ + 2^w₀ * (…)` and high = `v₀ / 2^w₀ + h₀ * (…)`.
  `Spec A L vals` says `A` has layout `L` (its radices are the products of `2^w` and of
  `h` over `L`) and that its digits are `refPack L (vals a)`. `spec_field`, `spec_lowOnly`,
  `spec_highOnly`, `spec_prod`, `spec_pi`, `spec_map` build it along the combinators.
* Bytes. `pack A n a : BitVec n` is `BitVec.ofNat n (low + A.lowR * high)` and
  `unpack A n b` reads `b.toNat`, rejecting values `≥ A.lowR * A.highR`. If
  `A.lowR * A.highR ≤ 2^n`: `unpack_pack : unpack A n (pack A n a) = some a`,
  `pack_injective`, `unpack_eq_some_iff : unpack A n b = some a ↔ pack A n a = b`,
  `unpack_eq_none_iff : unpack A n b = none ↔ A.lowR * A.highR ≤ b.toNat`, and
  `pack_toNat : (pack A n a).toNat = low + A.lowR * high`.
-/

namespace Alias29.U2752.Wire
set_option autoImplicit false

/-- `x + a * y` as an element of `Fin (a * b)`. -/
def pairFin {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a * b) :=
  ⟨x.val + a * y.val, by
    have hb : y.val + 1 ≤ b := y.isLt
    calc x.val + a * y.val < a + a * y.val := Nat.add_lt_add_right x.isLt _
      _ = a * (y.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ a * b := Nat.mul_le_mul_left _ hb⟩

/-- `(z % a, z / a)`. -/
def unpairFin {a b : Nat} (z : Fin (a * b)) : Fin a × Fin b :=
  have pa : 0 < a := Nat.pos_of_ne_zero (fun e => by
    have h : z.val < a * b := z.isLt
    simp [e] at h)
  (⟨z.val % a, Nat.mod_lt _ pa⟩,
   ⟨z.val / a, (Nat.div_lt_iff_lt_mul pa).mpr (by
      have h : z.val < a * b := z.isLt
      exact Nat.lt_of_lt_of_eq h (Nat.mul_comm a b))⟩)

theorem unpair_pair {a b : Nat} (x : Fin a) (y : Fin b) :
    unpairFin (pairFin x y) = (x, y) := by
  have pa : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (x.val + a * y.val) % a = x.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  · show (x.val + a * y.val) / a = y.val
    rw [Nat.add_mul_div_left _ _ pa, Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem pair_unpair {a b : Nat} (z : Fin (a * b)) :
    pairFin (unpairFin z).1 (unpairFin z).2 = z :=
  Fin.ext (Nat.mod_add_div z.val a)

theorem pairFin_val {a b : Nat} (x : Fin a) (y : Fin b) :
    (pairFin x y).val = x.val + a * y.val := rfl

/-- A bijection with a pair of digits, low strip first. -/
structure Split (α : Type) where
  lowR : Nat
  highR : Nat
  enc : α → Fin lowR × Fin highR
  dec : Fin lowR × Fin highR → α
  dec_enc : ∀ a, dec (enc a) = a
  enc_dec : ∀ x, enc (dec x) = x

namespace Split

theorem enc_injective {α : Type} (A : Split α) {a b : α} (h : A.enc a = A.enc b) : a = b := by
  rw [← A.dec_enc a, h, A.dec_enc]

/-- One field of radix `2^w * h`, split as `v % 2^w` and `v / 2^w`. -/
def field (w h : Nat) : Split (Fin (2^w * h)) where
  lowR := 2^w
  highR := h
  enc v := unpairFin v
  dec x := pairFin x.1 x.2
  dec_enc v := pair_unpair v
  enc_dec x := unpair_pair x.1 x.2

theorem field_low (w h : Nat) (v : Fin (2^w * h)) : ((field w h).enc v).1.val = v.val % 2^w := rfl
theorem field_high (w h : Nat) (v : Fin (2^w * h)) : ((field w h).enc v).2.val = v.val / 2^w := rfl

/-- A field held entirely in the low strip. -/
def lowOnly (w : Nat) : Split (Fin (2^w)) where
  lowR := 2^w
  highR := 1
  enc v := (v, ⟨0, Nat.one_pos⟩)
  dec x := x.1
  dec_enc _ := rfl
  enc_dec x := Prod.ext rfl (Fin.ext (by have h := x.2.isLt; show 0 = x.2.val; omega))

/-- A field held entirely in the high strip. -/
def highOnly (h : Nat) : Split (Fin h) where
  lowR := 1
  highR := h
  enc v := (⟨0, Nat.one_pos⟩, v)
  dec x := x.2
  dec_enc _ := rfl
  enc_dec x := Prod.ext (Fin.ext (by have h := x.1.isLt; show 0 = x.1.val; omega)) rfl

/-- The empty product. -/
def unit : Split Unit where
  lowR := 1
  highR := 1
  enc _ := (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)
  dec _ := ()
  dec_enc _ := rfl
  enc_dec x := Prod.ext (Fin.ext (by have h := x.1.isLt; show 0 = x.1.val; omega))
    (Fin.ext (by have h := x.2.isLt; show 0 = x.2.val; omega))

/-- Two codecs side by side, the first one least significant in both strips. -/
def prod {α β : Type} (A : Split α) (B : Split β) : Split (α × β) where
  lowR := A.lowR * B.lowR
  highR := A.highR * B.highR
  enc p := (pairFin (A.enc p.1).1 (B.enc p.2).1, pairFin (A.enc p.1).2 (B.enc p.2).2)
  dec x := (A.dec ((unpairFin x.1).1, (unpairFin x.2).1),
            B.dec ((unpairFin x.1).2, (unpairFin x.2).2))
  dec_enc p := by
    obtain ⟨a, b⟩ := p
    simp only [unpair_pair, Prod.mk.eta, A.dec_enc, B.dec_enc]
  enc_dec x := by
    simp only [A.enc_dec, B.enc_dec, pair_unpair]

theorem prod_low {α β : Type} (A : Split α) (B : Split β) (p : α × β) :
    ((prod A B).enc p).1.val = (A.enc p.1).1.val + A.lowR * (B.enc p.2).1.val := rfl
theorem prod_high {α β : Type} (A : Split α) (B : Split β) (p : α × β) :
    ((prod A B).enc p).2.val = (A.enc p.1).2.val + A.highR * (B.enc p.2).2.val := rfl

/-- Transport along an equivalence. -/
def map {α β : Type} (e : α ≃ β) (A : Split α) : Split β where
  lowR := A.lowR
  highR := A.highR
  enc b := A.enc (e.symm b)
  dec x := e (A.dec x)
  dec_enc b := by simp only [A.dec_enc, Equiv.apply_symm_apply]
  enc_dec x := by simp only [Equiv.symm_apply_apply, A.enc_dec]

/-- `Fin.cons` as an equivalence. -/
def consEquiv {n : Nat} (β : Fin (n+1) → Type) :
    β 0 × ((i : Fin n) → β i.succ) ≃ ((i : Fin (n+1)) → β i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    obtain ⟨_, _⟩ := p
    simp only [Fin.cons_zero, Fin.tail_cons]
  right_inv f := Fin.cons_self_tail f

/-- Functions on `Fin 0`. -/
def nilEquiv (β : Fin 0 → Type) : Unit ≃ ((i : Fin 0) → β i) where
  toFun _ i := i.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => i.elim0

/-- The iterated product over `Fin n`, component 0 least significant. -/
def pi : {n : Nat} → {β : Fin n → Type} → ((i : Fin n) → Split (β i)) →
    Split ((i : Fin n) → β i)
  | 0, β, _ => map (nilEquiv β) unit
  | _+1, β, C => map (consEquiv β) (prod (C 0) (pi fun i => C i.succ))

theorem pi_lowR : ∀ {n : Nat} {β : Fin n → Type} (C : (i : Fin n) → Split (β i)),
    (pi C).lowR = (List.ofFn fun i => (C i).lowR).prod
  | 0, _, _ => rfl
  | _+1, _, C => by
    rw [List.ofFn_succ, List.prod_cons, ← pi_lowR (fun i => C i.succ)]
    rfl

theorem pi_highR : ∀ {n : Nat} {β : Fin n → Type} (C : (i : Fin n) → Split (β i)),
    (pi C).highR = (List.ofFn fun i => (C i).highR).prod
  | 0, _, _ => rfl
  | _+1, _, C => by
    rw [List.ofFn_succ, List.prod_cons, ← pi_highR (fun i => C i.succ)]
    rfl

/-! ### The list reference -/

/-- Field zero least significant: low `v % 2^w + 2^w * …`, high `v / 2^w + h * …`. -/
def refPack : List (Nat × Nat) → List Nat → Nat × Nat
  | p :: L, v :: vs =>
    let r := refPack L vs
    (v % 2^p.1 + 2^p.1 * r.1, v / 2^p.1 + p.2 * r.2)
  | _, _ => (0, 0)

/-- Product of the low radices `2^w` of a layout. -/
def lowProd (L : List (Nat × Nat)) : Nat := (L.map fun p => 2^p.1).prod
/-- Product of the high radices `h` of a layout. -/
def highProd (L : List (Nat × Nat)) : Nat := (L.map Prod.snd).prod

theorem refPack_append : ∀ (L₁ L₂ : List (Nat × Nat)) (v₁ v₂ : List Nat),
    v₁.length = L₁.length →
    refPack (L₁ ++ L₂) (v₁ ++ v₂) =
      ((refPack L₁ v₁).1 + lowProd L₁ * (refPack L₂ v₂).1,
       (refPack L₁ v₁).2 + highProd L₁ * (refPack L₂ v₂).2)
  | [], _, [], _, _ => by
    simp only [List.nil_append, refPack, lowProd, highProd, List.map_nil, List.prod_nil,
      Nat.zero_add, Nat.one_mul]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | p :: L₁, L₂, v :: v₁, v₂, h => by
    have h' : v₁.length = L₁.length := by simpa using h
    simp only [List.cons_append, refPack, refPack_append L₁ L₂ v₁ v₂ h', lowProd, highProd,
      List.map_cons, List.prod_cons]
    refine Prod.ext ?_ ?_
    · show v % 2^p.1 + 2^p.1 * ((refPack L₁ v₁).1 +
          (L₁.map fun p => 2^p.1).prod * (refPack L₂ v₂).1) =
        v % 2^p.1 + 2^p.1 * (refPack L₁ v₁).1 +
          2^p.1 * (L₁.map fun p => 2^p.1).prod * (refPack L₂ v₂).1
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    · show v / 2^p.1 + p.2 * ((refPack L₁ v₁).2 + (L₁.map Prod.snd).prod * (refPack L₂ v₂).2) =
        v / 2^p.1 + p.2 * (refPack L₁ v₁).2 + p.2 * (L₁.map Prod.snd).prod * (refPack L₂ v₂).2
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- `A` has layout `L`, and its digits are the list reference on `vals a`. -/
def Spec {α : Type} (A : Split α) (L : List (Nat × Nat)) (vals : α → List Nat) : Prop :=
  A.lowR = lowProd L ∧ A.highR = highProd L ∧
    ∀ a, (vals a).length = L.length ∧ refPack L (vals a) = ((A.enc a).1.val, (A.enc a).2.val)

theorem spec_field (w h : Nat) : Spec (field w h) [(w, h)] fun v => [v.val] := by
  refine ⟨by simp [lowProd, field], by simp [highProd, field], fun v => ⟨rfl, ?_⟩⟩
  simp only [refPack, Nat.mul_zero, Nat.add_zero]
  rfl

theorem spec_lowOnly (w : Nat) : Spec (lowOnly w) [(w, 1)] fun v => [v.val] := by
  refine ⟨by simp [lowProd, lowOnly], by simp [highProd, lowOnly], fun v => ⟨rfl, ?_⟩⟩
  simp only [refPack, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt v.isLt,
    Nat.div_eq_of_lt v.isLt]
  rfl

theorem spec_highOnly (h : Nat) : Spec (highOnly h) [(0, h)] fun v => [v.val] := by
  refine ⟨by simp [lowProd, highOnly], by simp [highProd, highOnly], fun v => ⟨rfl, ?_⟩⟩
  simp only [refPack, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.div_one]
  rfl

theorem spec_unit : Spec unit [] fun _ => [] :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem spec_prod {α β : Type} {A : Split α} {B : Split β} {LA LB : List (Nat × Nat)}
    {va : α → List Nat} {vb : β → List Nat} (hA : Spec A LA va) (hB : Spec B LB vb) :
    Spec (prod A B) (LA ++ LB) fun p => va p.1 ++ vb p.2 := by
  obtain ⟨al, ah, ae⟩ := hA
  obtain ⟨bl, bh, be⟩ := hB
  refine ⟨?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · show A.lowR * B.lowR = _
    rw [al, bl, lowProd, lowProd, lowProd, List.map_append, List.prod_append]
  · show A.highR * B.highR = _
    rw [ah, bh, highProd, highProd, highProd, List.map_append, List.prod_append]
  · rw [List.length_append, List.length_append, (ae p.1).1, (be p.2).1]
  · rw [refPack_append _ _ _ _ (ae p.1).1, (ae p.1).2, (be p.2).2, ← al, ← ah]
    rfl

theorem spec_map {α β : Type} {A : Split α} {L : List (Nat × Nat)} {vals : α → List Nat}
    (e : α ≃ β) (hA : Spec A L vals) : Spec (map e A) L fun b => vals (e.symm b) :=
  ⟨hA.1, hA.2.1, fun b => hA.2.2 (e.symm b)⟩

theorem spec_pi : ∀ {n : Nat} {β : Fin n → Type} {C : (i : Fin n) → Split (β i)}
    {L : Fin n → List (Nat × Nat)} {vals : (i : Fin n) → β i → List Nat},
    (∀ i, Spec (C i) (L i) (vals i)) →
    Spec (pi C) (List.ofFn L).flatten fun f => (List.ofFn fun i => vals i (f i)).flatten
  | 0, β, C, L, vals, _ => by
    have h := spec_map (nilEquiv β) spec_unit
    simpa [pi] using h
  | n+1, β, C, L, vals, hC => by
    have h := spec_map (consEquiv β) (spec_prod (hC 0) (spec_pi (fun i => hC i.succ)))
    simp only [List.ofFn_succ, List.flatten_cons]
    exact h

/-! ### Bytes -/

/-- The packed integer: low digit plus `lowR` times the high digit. -/
def value {α : Type} (A : Split α) (a : α) : Nat := (A.enc a).1.val + A.lowR * (A.enc a).2.val

theorem value_lt {α : Type} (A : Split α) (a : α) : A.value a < A.lowR * A.highR :=
  (pairFin (A.enc a).1 (A.enc a).2).isLt

/-- The signature as an `n`-bit little-endian word. -/
def pack {α : Type} (A : Split α) (n : Nat) (a : α) : BitVec n := BitVec.ofNat n (A.value a)

/-- Read an `n`-bit word, rejecting values at or above `lowR * highR`. -/
def unpack {α : Type} (A : Split α) (n : Nat) (b : BitVec n) : Option α :=
  if h : b.toNat < A.lowR * A.highR then some (A.dec (unpairFin ⟨b.toNat, h⟩)) else none

theorem pack_toNat {α : Type} (A : Split α) (n : Nat) (fits : A.lowR * A.highR ≤ 2^n) (a : α) :
    (A.pack n a).toNat = (A.enc a).1.val + A.lowR * (A.enc a).2.val := by
  rw [pack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (A.value_lt a) fits)]
  rfl

theorem unpack_pack {α : Type} (A : Split α) (n : Nat) (fits : A.lowR * A.highR ≤ 2^n) (a : α) :
    A.unpack n (A.pack n a) = some a := by
  have e := A.pack_toNat n fits a
  unfold unpack
  rw [dif_pos (e ▸ A.value_lt a)]
  have q : (⟨(A.pack n a).toNat, e ▸ A.value_lt a⟩ : Fin (A.lowR * A.highR)) =
      pairFin (A.enc a).1 (A.enc a).2 := Fin.ext e
  rw [q, unpair_pair, Prod.mk.eta, A.dec_enc]

theorem pack_injective {α : Type} (A : Split α) (n : Nat) (fits : A.lowR * A.highR ≤ 2^n) :
    Function.Injective (A.pack n) := by
  intro a b h
  have ha := A.unpack_pack n fits a
  rw [h, A.unpack_pack n fits b] at ha
  exact (Option.some.inj ha).symm

theorem unpack_eq_some_iff {α : Type} (A : Split α) (n : Nat) (fits : A.lowR * A.highR ≤ 2^n)
    (b : BitVec n) (a : α) : A.unpack n b = some a ↔ A.pack n a = b := by
  constructor
  · unfold unpack
    split
    next h =>
      intro eq
      cases Option.some.inj eq
      apply BitVec.eq_of_toNat_eq
      rw [A.pack_toNat n fits, A.enc_dec]
      exact Nat.mod_add_div b.toNat A.lowR
    next => intro eq; cases eq
  · rintro rfl
    exact A.unpack_pack n fits a

theorem unpack_eq_none_iff {α : Type} (A : Split α) (n : Nat) (b : BitVec n) :
    A.unpack n b = none ↔ A.lowR * A.highR ≤ b.toNat := by
  unfold unpack
  split
  next h => simp only [reduceCtorEq, false_iff, Nat.not_le]; exact h
  next h => simp only [true_iff]; exact Nat.le_of_not_lt h

end Split

#print axioms unpair_pair
#print axioms pair_unpair
#print axioms pairFin_val
#print axioms Split.enc_injective
#print axioms Split.field_low
#print axioms Split.field_high
#print axioms Split.prod_low
#print axioms Split.prod_high
#print axioms Split.pi_lowR
#print axioms Split.pi_highR
#print axioms Split.refPack_append
#print axioms Split.spec_field
#print axioms Split.spec_lowOnly
#print axioms Split.spec_highOnly
#print axioms Split.spec_unit
#print axioms Split.spec_prod
#print axioms Split.spec_map
#print axioms Split.spec_pi
#print axioms Split.value_lt
#print axioms Split.pack_toNat
#print axioms Split.unpack_pack
#print axioms Split.pack_injective
#print axioms Split.unpack_eq_some_iff
#print axioms Split.unpack_eq_none_iff
end Alias29.U2752.Wire
