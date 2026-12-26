import Top2752Leaves

/-!
# The retained top of the 2,752 signer

Statement.

* A `Scan` is a search of the HT3 heap: from the 412 terminal triples to an optional result
  (`Out`) carrying the selected top pair (`pair`, as `(left, right)`). Neither of the image's
  passes is modelled here: the first pass (planned as `Top2752Scan`) and the recovery pass
  (planned as `Top2752Recovery`) come later, and every theorem below holds for any `Scan`.
* `cached s sk : OracleComp HashSpec (Option (Top2752 s))` is the signer's retained top: the
  412 leaves with all chain marks (`Top2752Leaves.leaves`), then the scan on their triples.
  `root s sk` is the same computation keeping only the pair, the form key generation needs.
  - `erase : Option.map (pair ∘ out) <$> cached s sk = root s sk`;
  - `cached_calls : calls h (cached s sk) = 380723 + calls h (s.run (triples L))` with
    `L = evalWithAnswerFn h (leaves sk)`;
  - `cached_leaves`: a retained top under `h` holds exactly `L`, which has the shape of
    `leaves_shape` (412 leaves, 22 chains, `width c` marks, all below `131 * 2^121`).
* Top split. For a top child `x` write `high x = x / 2^19`, `residue x = high x % 5`,
  `token x = high x / 5 % 75723` and `quotient x = high x / (5 * 75723)`.
  - `split : x = x % 2^19 + 2^19 * (residue x + 5 * (token x + 75723 * quotient x))`;
  - `quotient_lt : x < 131 * 2^120 → quotient x < 2^62 * 190214365`, so `topField` lands in
    the type of `Sig2752.top` (wire field 139). The bound `x < 131 * 2^120` is a hypothesis:
    an abstract `Scan` does not supply it, and it has to be proved for the real scan;
  - `pkResidue_eq`: the public-key residue `(high x + high y) % 5` of key generation is
    `(residue x + residue y) % 5`;
  - `markFor p leaf3` is the token the digest gate compares for an HT3 leaf: that of the
    right child when `leaf3 < 256`, else of the left child.

What is tied to the image, by hand and not by a machine proof: the order (all leaves, then the
scan) and the split are those of docs/SignerImage2752Run.md step 1 and of
`tools/check_keygen_image_2752.py` (`keygen`) and `tools/check_signer_2752.py` (`first_salt`).
Not modelled: key generation's digest and public-key packing after the scan (only the
residue `pkResidue` is stated). Until the recovery pass lands, a `cached` built from a
first-pass scan covers the first pass only.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (calls calls_bind calls_map)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

def triples (ls : List Leaf) : List (Node × Node × Node) := ls.map triple

/-- A search of the HT3 heap from the terminal triples. -/
structure Scan where
  Out : Type
  run : List (Node × Node × Node) → OracleComp HashSpec (Option Out)
  /-- The selected top pair as `(left, right)`: `markFor` reads the right child when the HT3
  leaf is below 256. -/
  pair : Out → Node × Node

/-- The retained top: all leaves with their marks, and the scan result. -/
structure Top2752 (s : Scan) where
  leaves : List Leaf
  out : s.Out

def cached (s : Scan) (sk : SecretKey) : OracleComp HashSpec (Option (Top2752 s)) :=
  leaves sk >>= fun ls => Option.map (fun o => (⟨ls, o⟩ : Top2752 s)) <$> s.run (triples ls)

def root (s : Scan) (sk : SecretKey) : OracleComp HashSpec (Option (Node × Node)) :=
  leaves sk >>= fun ls => Option.map s.pair <$> s.run (triples ls)

theorem erase (s : Scan) (sk : SecretKey) :
    Option.map (fun t : Top2752 s => s.pair t.out) <$> cached s sk = root s sk := by
  unfold cached root
  rw [map_bind]
  refine bind_congr fun ls => ?_
  rw [Functor.map_map]
  congr 1
  funext o
  cases o <;> rfl

theorem cached_calls (s : Scan) (sk : SecretKey) (h : Hash) :
    calls h (cached s sk) =
      380723 + calls h (s.run (triples (evalWithAnswerFn h (leaves sk)))) := by
  unfold cached
  rw [calls_bind, leaves_calls, calls_map]

theorem eval_bind_some {α β γ : Type} (h : Hash) (p : OracleComp HashSpec α)
    (r : α → OracleComp HashSpec (Option β)) (mk : α → β → γ) {t : γ}
    (e : evalWithAnswerFn h (p >>= fun a => Option.map (mk a) <$> r a) = some t) :
    ∃ b, t = mk (evalWithAnswerFn h p) b := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map] at e
  generalize evalWithAnswerFn h (r (evalWithAnswerFn h p)) = o at e
  cases o with
  | none => cases e
  | some b => exact ⟨b, (Option.some.inj e).symm⟩

theorem cached_leaves (s : Scan) (sk : SecretKey) (h : Hash) {t : Top2752 s}
    (e : evalWithAnswerFn h (cached s sk) = some t) :
    t.leaves = evalWithAnswerFn h (leaves sk) ∧
      t.leaves.length = 412 ∧ Shaped t.leaves := by
  obtain ⟨b, hb⟩ := eval_bind_some h (leaves sk) (fun ls => s.run (triples ls))
    (fun ls o => (⟨ls, o⟩ : Top2752 s)) e
  have hl : t.leaves = evalWithAnswerFn h (leaves sk) := by rw [hb]
  rw [hl]
  exact ⟨rfl, leaves_shape h sk⟩

/-! ### The top split -/

def high (x : Node) : Nat := x.toNat / 2^19
def residue (x : Node) : Nat := high x % 5
def token (x : Node) : Nat := high x / 5 % 75723
def quotient (x : Node) : Nat := high x / (5 * 75723)

theorem split (x : Node) :
    x.toNat = x.toNat % 2^19 + 2^19 * (residue x + 5 * (token x + 75723 * quotient x)) := by
  have a := Nat.mod_add_div x.toNat (2^19)
  have b := Nat.mod_add_div (high x) 5
  have c := Nat.mod_add_div (high x / 5) 75723
  have d : high x / 5 / 75723 = quotient x := Nat.div_div_eq_div_mul _ _ _
  unfold residue token
  rw [← d]
  unfold high at b c ⊢
  omega

theorem quotient_lt {x : Node} (hx : x.toNat < 131 * 2^120) : quotient x < 2^62 * 190214365 := by
  unfold quotient high
  rw [Nat.div_div_eq_div_mul]
  refine (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_of_lt_of_le hx ?_)
  decide

/-- Wire field 139 for a top child. -/
def topField (x : Node) (hx : x.toNat < 131 * 2^120) : Fin (2^62 * 190214365) :=
  ⟨quotient x, quotient_lt hx⟩

theorem token_lt (x : Node) : token x < 75723 := Nat.mod_lt _ (by decide)
theorem residue_lt (x : Node) : residue x < 5 := Nat.mod_lt _ (by decide)

/-- The residue key generation packs into the public key. -/
def pkResidue (p : Node × Node) : Nat := (high p.1 + high p.2) % 5

theorem pkResidue_eq (p : Node × Node) : pkResidue p = (residue p.1 + residue p.2) % 5 :=
  Nat.add_mod _ _ _

/-- The token compared by the digest gate for HT3 leaf `leaf3`: the opposite child's. -/
def markFor (p : Node × Node) (leaf3 : Nat) : Nat := token (if leaf3 < 256 then p.2 else p.1)

#print axioms erase
#print axioms cached_calls
#print axioms eval_bind_some
#print axioms cached_leaves
#print axioms split
#print axioms quotient_lt
#print axioms token_lt
#print axioms residue_lt
#print axioms pkResidue_eq
end Alias29.U2752.Top
