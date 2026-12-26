import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the descriptor-level reader of the 2,752 wire, and the
proof that it reads field `i` of `pack s` as `Sig2752`'s field `i`.

What the verifier image does on main. `VerifierImageData.fixed i` (fields 1 to 143) and
`pathRow k` (fields 144 to 179) are the image's descriptors: `[high radix, start bit of the
low digit, width of the low digit, sibling modulus]`; the low digit is read from the 2,549-byte
low strip at the start bit, the high digit is the next mixed-radix digit of the 203-byte
high strip (docs/VerifierImage2752.md, Wire choices). The machine code that performs these
reads is NOT proved on main (the doc: end-to-end proofs of the image remain open; only
`PathUnpack` proves the path-field bit splice on a machine state, for an arbitrary `Layout`
that is not tied to `pathRow`). This file therefore states the reader at the level of the
descriptor data, which is what the image's own tables say.

Definitions: `lowStart L i` (sum of the low widths before `i`), `highStart L i` (product of the
high radices before `i`), `readField L low high i` (low digit at `lowStart` of width `w`
plus `2^w` times the high digit at `highStart` of radix `h`).
Theorems:
* `read_pack`: for `i < 180`, reading the layout of `k` from the low strip and the high strip
  of `pack s` returns `(fields s)[i]`.
* `desc_fixed`: for `1 ≤ i ≤ 143` the image descriptor `fixed i` has exactly the radix,
  start bit and width that `layout k` gives at index `i` (`layout_eq` gives widths and radices;
  this adds the start bits as the prefix sums, for the fields of positive width: the start bit of
  the width-0 nonce fields 134 to 138 is 0 in `fixed` and is not read).
* `desc_path`: the same for `pathRow k`: entry `i` has radix `pathRadix m`, start bit
  `16648 + 104 i = lowStart (layout k) (144 + i)`, width 104, modulus `m = pathMod k i`.
* `image_read_fixed`, `image_read_path`: the descriptor reader `descRead` (radix, start bit,
  width of one descriptor) applied to `fixed (j+1)` returns `(fields s)[j+1]` for `j < 143`,
  and applied to entry `i` of `pathRow k` returns `(fields s)[144+i]`.
Not proved here (open on main): that the image's machine code computes `descRead`.
The hypotheses are jointly satisfiable: only `k`, `s` and `i` bound by `i < 180`. -/

namespace Alias29.U2752.Wire
open Alias29.U2752.Verifier
set_option autoImplicit false

def lowStart (L : List (Nat × Nat)) (i : Nat) : Nat := ((L.take i).map Prod.fst).sum
def highStart (L : List (Nat × Nat)) (i : Nat) : Nat := ((L.take i).map Prod.snd).prod

def readField (L : List (Nat × Nat)) (low high i : Nat) : Nat :=
  (low / 2^(lowStart L i)) % 2^(L.getD i (0,1)).1 +
    2^(L.getD i (0,1)).1 * ((high / highStart L i) % (L.getD i (0,1)).2)

inductive Bounded : List (Nat × Nat) → List Nat → Prop
  | nil : Bounded [] []
  | cons {p : Nat × Nat} {v : Nat} {L : List (Nat × Nat)} {vs : List Nat} :
      v < 2^p.1 * p.2 → Bounded L vs → Bounded (p :: L) (v :: vs)

theorem bounded_append {L₁ L₂ : List (Nat × Nat)} {v₁ v₂ : List Nat}
    (h₁ : Bounded L₁ v₁) (h₂ : Bounded L₂ v₂) : Bounded (L₁ ++ L₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hv _ ih => exact Bounded.cons hv ih

theorem bounded_ofFn : ∀ {n : Nat} (L : Fin n → Nat × Nat) (v : Fin n → Nat),
    (∀ i, v i < 2^(L i).1 * (L i).2) → Bounded (List.ofFn L) (List.ofFn v)
  | 0, _, _, _ => by
    rw [List.ofFn_zero, List.ofFn_zero]
    exact Bounded.nil
  | n+1, L, v, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact Bounded.cons (h 0) (bounded_ofFn (fun i => L i.succ) (fun i => v i.succ) fun i => h i.succ)

theorem decode {L : List (Nat × Nat)} {vs : List Nat} (h : Bounded L vs) :
    ∀ i, i < L.length →
      (Split.refPack L vs).1 / 2^(lowStart L i) % 2^(L.getD i (0,1)).1 =
        vs.getD i 0 % 2^(L.getD i (0,1)).1 ∧
      (Split.refPack L vs).2 / highStart L i % (L.getD i (0,1)).2 =
        vs.getD i 0 / 2^(L.getD i (0,1)).1 := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons p v L vs hv tl ih =>
    intro i hi
    have hp : 0 < 2^p.1 := Nat.two_pow_pos _
    have hv' : v / 2^p.1 < p.2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [Nat.mul_comm]; exact hv)
    have hlow : ∀ r : Nat, (v % 2^p.1 + 2^p.1 * r) / 2^p.1 = r := fun r => by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (fun e => by
      rw [e, Nat.mul_zero] at hv
      exact Nat.not_lt_zero _ hv)
    have hhigh : ∀ r : Nat, (v / 2^p.1 + p.2 * r) / p.2 = r := fun r => by
      rw [Nat.add_mul_div_left _ _ hp2, Nat.div_eq_of_lt hv', Nat.zero_add]
    cases i with
    | zero =>
      simp only [Split.refPack, lowStart, highStart, List.take_zero, List.map_nil, List.sum_nil,
        List.prod_nil, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv']
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have ih' := ih i hi'
      simp only [Split.refPack, lowStart, highStart, List.take_succ_cons, List.map_cons,
        List.sum_cons, List.prod_cons, List.getD_cons_succ, Nat.pow_add]
      simp only [lowStart, highStart] at ih'
      rw [← Nat.div_div_eq_div_mul, hlow, ← Nat.div_div_eq_div_mul, hhigh]
      exact ih'

theorem bounded_fields (k : Fin 4) (s : Sig2752 k) : Bounded (layout k) (fields s) := by
  unfold layout fields
  have hn (i : Fin 4) : (s.leafNonce i).val < 2^(0:Nat) * leafNonceR i := by
    rw [Nat.pow_zero, Nat.one_mul]; exact (s.leafNonce i).isLt
  have h0 : s.ringNonce.val < 2^(0:Nat) * 5 := by
    rw [Nat.pow_zero, Nat.one_mul]; exact s.ringNonce.isLt
  have hs : s.salt.val < 2^92 * 1 := by
    rw [Nat.mul_one]; exact s.salt.isLt
  exact Bounded.cons hs (Bounded.cons s.guard.isLt (bounded_append
    (bounded_ofFn _ _ fun i => (s.marks i).isLt)
    (Bounded.cons s.lastTip.isLt (bounded_append (bounded_ofFn _ _ hn)
      (Bounded.cons h0 (Bounded.cons s.top.isLt (bounded_append
        (bounded_ofFn _ _ fun i => (s.leaf i).isLt)
        (bounded_ofFn _ _ fun i => (s.path i).isLt))))))))

theorem read_pack (k : Fin 4) (s : Sig2752 k) {i : Nat} (hi : i < 180) :
    readField (layout k) ((pack s).toNat % 256^2549) ((pack s).toNat / 256^2549) i =
      (fields s).getD i 0 := by
  obtain ⟨e, hlo, _⟩ := pack_toNat s
  have hl : 0 < 256^2549 := by positivity
  have m : (pack s).toNat % 256^2549 = (Split.refPack (layout k) (fields s)).1 := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have d : (pack s).toNat / 256^2549 = (Split.refPack (layout k) (fields s)).2 := by
    rw [e, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [m, d]
  have hi' : i < (layout k).length := by rw [layout_length]; exact hi
  obtain ⟨a, b⟩ := decode (bounded_fields k s) i hi'
  unfold readField
  rw [a, b]
  exact Nat.mod_add_div _ _

set_option exponentiation.threshold 25000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem desc_fixed : ∀ k : Fin 4, ∀ j : Fin 143,
    (fixed (j.val+1)).getD 0 0 = ((layout k).getD (j.val+1) (0,1)).2 ∧
    (((layout k).getD (j.val+1) (0,1)).1 = 0 ∨
      (fixed (j.val+1)).getD 1 0 = lowStart (layout k) (j.val+1)) ∧
    (fixed (j.val+1)).getD 2 0 = ((layout k).getD (j.val+1) (0,1)).1 := by
  decide +kernel

set_option exponentiation.threshold 25000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem desc_path : ∀ k : Fin 4, ∀ i : Fin 36,
    (pathRow k.val).getD (4*i.val) 0 = ((layout k).getD (144+i.val) (0,1)).2 ∧
    (pathRow k.val).getD (4*i.val+1) 0 = lowStart (layout k) (144+i.val) ∧
    (pathRow k.val).getD (4*i.val+2) 0 = ((layout k).getD (144+i.val) (0,1)).1 ∧
    (pathRow k.val).getD (4*i.val+3) 0 = pathMod k i := by
  decide +kernel

/-- The image's reader of one descriptor: high radix `r`, start bit `st`, low width `w`. -/
def descRead (r st w low high hs : Nat) : Nat :=
  (low / 2^st) % 2^w + 2^w * ((high / hs) % r)

theorem image_read_fixed (k : Fin 4) (s : Sig2752 k) (j : Fin 143) :
    descRead ((fixed (j.val+1)).getD 0 0) ((fixed (j.val+1)).getD 1 0) ((fixed (j.val+1)).getD 2 0)
        ((pack s).toNat % 256^2549) ((pack s).toNat / 256^2549)
        (highStart (layout k) (j.val+1)) = (fields s).getD (j.val+1) 0 := by
  obtain ⟨a, b, c⟩ := desc_fixed k j
  have := read_pack k s (i := j.val+1) (by omega)
  unfold readField at this
  unfold descRead
  rw [a, c]
  rcases b with h0 | hb
  · simp only [h0, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.one_mul] at this ⊢
    exact this
  · rw [hb]
    exact this

theorem image_read_path (k : Fin 4) (s : Sig2752 k) (i : Fin 36) :
    descRead ((pathRow k.val).getD (4*i.val) 0) ((pathRow k.val).getD (4*i.val+1) 0)
        ((pathRow k.val).getD (4*i.val+2) 0)
        ((pack s).toNat % 256^2549) ((pack s).toNat / 256^2549)
        (highStart (layout k) (144+i.val)) = (fields s).getD (144+i.val) 0 := by
  obtain ⟨a, b, c, _⟩ := desc_path k i
  have := read_pack k s (i := 144+i.val) (by omega)
  unfold readField at this
  unfold descRead
  rw [a, b, c]
  exact this

#print axioms bounded_fields
#print axioms decode
#print axioms read_pack
#print axioms desc_fixed
#print axioms desc_path
#print axioms image_read_fixed
#print axioms image_read_path
end Alias29.U2752.Wire
