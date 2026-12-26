import Wire2752Split
import VerifierPathDigits

/-!
# The 2,752-byte signature record and its codec

Statement.

* `Sig2752 k` is the signature as its 180 wire fields, for path profile `k : Fin 4`
  (`k = a + 2b`, `a` the short HT1 branch, `b` the short HT3 branch). Field `i` is
  `field i < 2^wᵢ * hᵢ`, split into a low digit `field i % 2^wᵢ` and a high digit
  `field i / 2^wᵢ`:
  - field 0, `salt : Fin (2^92)` (w 92, h 1);
  - field 1, `guard : Fin (2^121 * 135)`, the ring's initial mark;
  - fields 2–132, `marks : Fin 131 → Fin (2^121 * 131)`: 46 ring row marks, then the
    21, 22, 21 WOTS tips of HT0, HT1, HT2 and the first 21 tips of HT3;
  - field 133, `lastTip : Fin (2^120 * 262)`, the 22nd HT3 tip (w 120, h 262);
  - fields 134–137, `leafNonce i : Fin [8,3,8,5][i]` and field 138, `ringNonce : Fin 5`
    (high strip only);
  - field 139, `top : Fin (2^62 * 190214365)`, the top quotient
    `(topSibling >> 19) / (5 * 75723)`;
  - fields 140–143, `leaf i : Fin (2^[101,100,100,101][i] * [1263,1237,1233,1242][i])`, the
    leaf-sibling quotients by the carries 54398, 55563, 55713, 55304;
  - fields 144–179, `path i : Fin (2^104 * pathRadix m)` with `m = (moduli k)[i]`, the path
    quotients of `VerifierPathDigits` (`pathField` builds one from a sibling, and
    `recover_pathField` gets the sibling back).
  Encoding choice: this is the sibling-remainder wire (second encoding of
  docs/reduction/CandidateWire2752.md, Addendum, lines 86-88), the one implemented by the
  verifier image (src/VerifierImageData.lean:48-57, `fixed`; docs/VerifierImage2752.md:40-48),
  the signer (docs/SignerImage2752Run.md step 5) and generators/pack_image_2752.py:47-56
  (`layout`, `reference_pack`). It is not the first encoding of that note (field 139 of
  radix 94,193,587 with the leaf siblings sent whole).
* Dependent or bounded: `Sig2752` is a dependent family, indexed by the profile. Only the
  path radices depend on it. The profile is not carried on the wire (it is derived from the
  coordinates), so `unpack` takes it as an argument, and the statements hold per profile.
* `pack : Sig2752 k → ShrincsGolf.Bytes 2752` and `unpack k : Bytes 2752 → Option (Sig2752 k)`.
  `pack_toNat`: `(pack s).toNat = low + 256^2549 * high` with
  `(low, high) = refPack (layout k) (fields s)`, `low < 256^2549` and
  `high < highProduct k ≤ 256^203`: the 2,549-byte low strip, then the 203 high bytes,
  field zero least significant in both (the same arithmetic as `reference_pack`).
* `unpack_pack : unpack k (pack s) = some s`; `pack_injective`;
  `unpack_eq_some_iff : unpack k b = some s ↔ pack s = b`;
  `unpack_eq_none_iff : unpack k b = none ↔ 256^2549 * highProduct k ≤ b.toNat`.
* Byte count: `low_radix : (sigSplit k).lowR = 256^2549`,
  `high_radix : (sigSplit k).highR = highProduct k`, `high_fits : … ≤ 256^203`, and
  `layout_eq`: the 180 pairs `(w, h)` are `(92, 1)`, then the verifier's descriptors
  `fixed 1 … fixed 143` (width, high radix), then `(104, pathRadix m)` for `m ∈ moduli k`.
-/

namespace Alias29.U2752.Wire
open Alias29.U2752.Verifier
set_option autoImplicit false

def leafNonceR (i : Fin 4) : Nat := [8, 3, 8, 5].getD i.val 0
def leafW (i : Fin 4) : Nat := [101, 100, 100, 101].getD i.val 0
def leafH (i : Fin 4) : Nat := [1263, 1237, 1233, 1242].getD i.val 0
/-- The edge modulus of path entry `i` in profile `k`. -/
def pathMod (k : Fin 4) (i : Fin 36) : Nat := (moduli k.val).getD i.val 0

/-- The 180 fields of a 2,752-byte signature, for path profile `k`. -/
structure Sig2752 (k : Fin 4) where
  salt : Fin (2^92)
  guard : Fin (2^121 * 135)
  marks : Fin 131 → Fin (2^121 * 131)
  lastTip : Fin (2^120 * 262)
  leafNonce : (i : Fin 4) → Fin (leafNonceR i)
  ringNonce : Fin 5
  top : Fin (2^62 * 190214365)
  leaf : (i : Fin 4) → Fin (2^(leafW i) * leafH i)
  path : (i : Fin 36) → Fin (2^104 * pathRadix (pathMod k i))

abbrev Tuple (k : Fin 4) :=
  Fin (2^92) × Fin (2^121 * 135) × (Fin 131 → Fin (2^121 * 131)) × Fin (2^120 * 262) ×
  ((i : Fin 4) → Fin (leafNonceR i)) × Fin 5 × Fin (2^62 * 190214365) ×
  ((i : Fin 4) → Fin (2^(leafW i) * leafH i)) ×
  ((i : Fin 36) → Fin (2^104 * pathRadix (pathMod k i)))

def tupleEquiv (k : Fin 4) : Tuple k ≃ Sig2752 k where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩
  invFun s := (s.salt, s.guard, s.marks, s.lastTip, s.leafNonce, s.ringNonce, s.top, s.leaf,
    s.path)
  left_inv _ := rfl
  right_inv _ := rfl

def tupleSplit (k : Fin 4) : Split (Tuple k) :=
  Split.prod (Split.lowOnly 92) <| Split.prod (Split.field 121 135) <|
  Split.prod (Split.pi fun _ : Fin 131 => Split.field 121 131) <|
  Split.prod (Split.field 120 262) <|
  Split.prod (Split.pi fun i => Split.highOnly (leafNonceR i)) <|
  Split.prod (Split.highOnly 5) <| Split.prod (Split.field 62 190214365) <|
  Split.prod (Split.pi fun i => Split.field (leafW i) (leafH i)) <|
  Split.pi fun i => Split.field 104 (pathRadix (pathMod k i))

/-- The codec of the 2,752 wire, profile `k`. -/
def sigSplit (k : Fin 4) : Split (Sig2752 k) := Split.map (tupleEquiv k) (tupleSplit k)

/-- The 180 pairs (low width, high radix), field zero first. -/
def layout (k : Fin 4) : List (Nat × Nat) :=
  (92, 1) :: (121, 135) :: (List.ofFn (fun _ : Fin 131 => ((121 : Nat), (131 : Nat))) ++
    (120, 262) :: (List.ofFn (fun i => ((0 : Nat), leafNonceR i)) ++
    (0, 5) :: (62, 190214365) :: (List.ofFn (fun i => (leafW i, leafH i)) ++
    List.ofFn (fun i => ((104 : Nat), pathRadix (pathMod k i))))))

/-- The 180 field values, field zero first. -/
def fields {k : Fin 4} (s : Sig2752 k) : List Nat :=
  s.salt.val :: s.guard.val :: (List.ofFn (fun i => (s.marks i).val) ++
    s.lastTip.val :: (List.ofFn (fun i => (s.leafNonce i).val) ++
    s.ringNonce.val :: s.top.val :: (List.ofFn (fun i => (s.leaf i).val) ++
    List.ofFn (fun i => (s.path i).val))))

theorem flatten_ofFn_single {γ : Type} : ∀ {n : Nat} (f : Fin n → γ),
    (List.ofFn fun i => [f i]).flatten = List.ofFn f
  | 0, _ => rfl
  | _+1, f => by
    rw [List.ofFn_succ, List.flatten_cons, flatten_ofFn_single (fun i => f i.succ),
      List.ofFn_succ]
    rfl

theorem spec_congr {α : Type} {A : Split α} {L L' : List (Nat × Nat)}
    {vals vals' : α → List Nat} (hL : L = L') (hv : ∀ a, vals a = vals' a)
    (h : Split.Spec A L vals) : Split.Spec A L' vals' := by
  subst hL
  have e : vals = vals' := funext hv
  subst e
  exact h

theorem spec_sig (k : Fin 4) : Split.Spec (sigSplit k) (layout k) fields := by
  have h := Split.spec_map (tupleEquiv k)
    (Split.spec_prod (Split.spec_lowOnly 92) <| Split.spec_prod (Split.spec_field 121 135) <|
      Split.spec_prod (Split.spec_pi fun _ => Split.spec_field 121 131) <|
      Split.spec_prod (Split.spec_field 120 262) <|
      Split.spec_prod (Split.spec_pi fun i => Split.spec_highOnly (leafNonceR i)) <|
      Split.spec_prod (Split.spec_highOnly 5) <| Split.spec_prod (Split.spec_field 62 190214365) <|
      Split.spec_prod (Split.spec_pi fun i => Split.spec_field (leafW i) (leafH i)) <|
      Split.spec_pi fun i => Split.spec_field 104 (pathRadix (pathMod k i)))
  refine spec_congr ?_ ?_ h
  · simp only [flatten_ofFn_single]
    rfl
  · intro s
    simp only [flatten_ofFn_single]
    rfl

set_option exponentiation.threshold 25000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem layout_eq : ∀ k : Fin 4, layout k =
    (92, 1) :: ((List.range 143).map fun j => ((fixed (j+1)).getD 2 0, (fixed (j+1)).getD 0 0)) ++
      (moduli k.val).map fun m => (104, pathRadix m) := by
  decide +kernel

set_option exponentiation.threshold 25000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem layout_radices : ∀ k : Fin 4,
    Split.lowProd (layout k) = 256^2549 ∧ Split.highProd (layout k) = highProduct k := by
  decide +kernel

theorem low_radix (k : Fin 4) : (sigSplit k).lowR = 256^2549 :=
  (spec_sig k).1.trans (layout_radices k).1

theorem high_radix (k : Fin 4) : (sigSplit k).highR = highProduct k :=
  (spec_sig k).2.1.trans (layout_radices k).2

theorem high_fits (k : Fin 4) : (sigSplit k).highR ≤ 256^203 :=
  high_radix k ▸ (capacity.2 k).2

theorem fits (k : Fin 4) : (sigSplit k).lowR * (sigSplit k).highR ≤ 2^(8*2752) := by
  have e : (256 : Nat)^2549 * 256^203 = 2^(8*2752) := by
    rw [Nat.pow_mul, ← Nat.pow_add]
  rw [low_radix, ← e]
  exact Nat.mul_le_mul_left _ (high_fits k)

/-- The signature bytes, as the contest's little-endian `Bytes 2752`. -/
def pack {k : Fin 4} (s : Sig2752 k) : ShrincsGolf.Bytes 2752 := (sigSplit k).pack (8*2752) s

/-- Parse 2,752 bytes for profile `k`; `none` when the high strip is out of range. -/
def unpack (k : Fin 4) (b : ShrincsGolf.Bytes 2752) : Option (Sig2752 k) :=
  (sigSplit k).unpack (8*2752) b

theorem pack_toNat {k : Fin 4} (s : Sig2752 k) :
    (pack s).toNat = (Split.refPack (layout k) (fields s)).1 +
        256^2549 * (Split.refPack (layout k) (fields s)).2 ∧
      (Split.refPack (layout k) (fields s)).1 < 256^2549 ∧
      (Split.refPack (layout k) (fields s)).2 < highProduct k := by
  have e := ((spec_sig k).2.2 s).2
  have e1 : (Split.refPack (layout k) (fields s)).1 = ((sigSplit k).enc s).1.val := by
    rw [e]
  have e2 : (Split.refPack (layout k) (fields s)).2 = ((sigSplit k).enc s).2.val := by
    rw [e]
  have p := Split.pack_toNat (sigSplit k) (8*2752) (fits k) s
  refine ⟨?_, ?_, ?_⟩
  · refine p.trans ((congrArg (fun r => ((sigSplit k).enc s).1.val +
      r * ((sigSplit k).enc s).2.val) (low_radix k)).trans ?_)
    rw [e1, e2]
  · rw [e1]
    exact Nat.lt_of_lt_of_eq ((sigSplit k).enc s).1.isLt (low_radix k)
  · rw [e2]
    exact Nat.lt_of_lt_of_eq ((sigSplit k).enc s).2.isLt (high_radix k)

set_option maxRecDepth 20000 in
theorem layout_length : ∀ k : Fin 4, (layout k).length = 180 := by
  decide +kernel

theorem fields_length {k : Fin 4} (s : Sig2752 k) : (fields s).length = 180 := by
  exact ((spec_sig k).2.2 s).1.trans (layout_length k)

theorem unpack_pack {k : Fin 4} (s : Sig2752 k) : unpack k (pack s) = some s :=
  (sigSplit k).unpack_pack _ (fits k) s

theorem pack_injective (k : Fin 4) : Function.Injective (@pack k) :=
  (sigSplit k).pack_injective _ (fits k)

theorem unpack_eq_some_iff (k : Fin 4) (b : ShrincsGolf.Bytes 2752) (s : Sig2752 k) :
    unpack k b = some s ↔ pack s = b :=
  (sigSplit k).unpack_eq_some_iff _ (fits k) b s

theorem unpack_eq_none_iff (k : Fin 4) (b : ShrincsGolf.Bytes 2752) :
    unpack k b = none ↔ 256^2549 * highProduct k ≤ b.toNat := by
  rw [unpack, Split.unpack_eq_none_iff, low_radix, high_radix]

/-! ### Path entries from siblings -/

theorem pathMod_mem (k : Fin 4) (i : Fin 36) : pathMod k i ∈ moduli k.val := by
  have hl : i.val < (moduli k.val).length := by rw [(profiles k).1]; exact i.isLt
  rw [pathMod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

/-- The path field for a sibling `x < 131 * 2^120`. -/
def pathField (k : Fin 4) (i : Fin 36) (x : Nat) (hx : x < 131 * 2^120) :
    Fin (2^104 * pathRadix (pathMod k i)) :=
  ⟨pathQuotient (pathMod k i) x, (path_roundtrip k (pathMod_mem k i) hx rfl).1⟩

theorem recover_pathField (k : Fin 4) (i : Fin 36) {x current : Nat} (hx : x < 131 * 2^120)
    (label : current % 2^120 % pathMod k i = x % 2^120 % pathMod k i) :
    recover (pathMod k i) (pathField k i x hx).val current = x :=
  (path_roundtrip k (pathMod_mem k i) hx label).2

#print axioms flatten_ofFn_single
#print axioms spec_congr
#print axioms spec_sig
#print axioms layout_eq
#print axioms layout_radices
#print axioms low_radix
#print axioms high_radix
#print axioms high_fits
#print axioms fits
#print axioms pack_toNat
#print axioms layout_length
#print axioms fields_length
#print axioms unpack_pack
#print axioms pack_injective
#print axioms unpack_eq_some_iff
#print axioms unpack_eq_none_iff
#print axioms pathMod_mem
#print axioms recover_pathField
end Alias29.U2752.Wire
