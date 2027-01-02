import Uniform2752FailureMask
/-!
# The 2,752 mask with scan-defined witnesses: `Bounds` proved

Uniform2752FailureMask leaves the witnesses `W` and the local bounds `Bounds` as named inputs. Here
each address's witness is the exhaustion of its own offer scan in the CarryPath model:
`exhausted (policy a).step offers 14 (init a y) (fun t => y (block a (draw a t)))`. The offers are
`(data ℓ).offers` distinct words of the address's own block, and `init` reads only the fixed data
F a outside the block (§2: "hold all higher blocks and the address's own block fixed").

* `Scan L ℓ`: per address the offer draws `draw a : Fin (data ℓ).offers ↪ J a`, a policy, and an init
  reading only `F a` off the block (`init_fixed`). The block lies in `F a` by `RowLayout.own`.
* `field_scan`: the field of a scan is just "the scan at the current table exhausts". The
  extension quantifier of §2 collapses because the scan reads only `F a`.
* `Scan.row`: the `FreshRetry.Row` at the address. Its prefix is `Unit`, its table is the block
  (size `card (J a)`), its offer addresses are the draws, and `short = False`.
* `Scan.stops_iff`: B v (the address fails after installing v) iff the row stops at v.
* `bounds`: `Bounds L (witness S)`. Every §4 field is proved, so `law_scan` needs no `Bounds`.
* (a) Size: `offers_le_card`, i.e. `(data ℓ).offers ≤ card (J a)`, follows from the draw
  embedding. `Row.ofCard` builds a Row from that inequality alone, for any policy and init.

NAMED INPUTS: `Layout` (blocks and disjointness, §3) and `Scans` (the draws, policies and init
with `init_fixed`). The identification of `Policy.step` with judgeAll acceptance
(Draw.accept versus judgeAll_ok/bad_iff), and of the scan with genuine sign executions (§2,
rootFail), is not claimed here.

CAVEAT (sign_image_2752.py 304-317, 655-658): `tree l` calls `offer (l+1)` on its ordered
children, so the draws an upper address reads are chosen by lower results. `Scan.draw` is fixed,
so this instance does not model that dependence; see the report of 27 Dec.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open ShrincsGolfCandidate.Match (pr pr_mono pr_equiv)
open Uniform2752.CarryPath (Policy Table)
open Uniform2752.CountScreen (data)
open Alias29.SignRetry (exhausted)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

variable {D : Finset Query}

/-- NAMED INPUT. The offer scan of every address of one row at judge layer ℓ. -/
structure Scan {A : Type} (L : RowLayout D A) (ℓ : ℕ) where
  draw : ∀ a, Fin (data ℓ).offers ↪ L.J a
  State : Type
  policy : A → Policy ℓ State
  init : A → (D → Ans) → State
  init_fixed : ∀ a (y y' : D → Ans),
    (∀ d ∈ L.F a, (∀ j, L.block a j ≠ d) → y d = y' d) → init a y = init a y'

namespace Scan
variable {A : Type} [Fintype A] {L : RowLayout D A} {ℓ : ℕ} (S : Scan L ℓ)

/-- The scan of `a` on table `y` exhausts (§2's completed zero). -/
def fails (a : A) (y : D → Ans) : Prop :=
  exhausted (S.policy a).step (data ℓ).offers 14 (S.init a y)
    (fun t => y (L.block a (S.draw a t))) = true

theorem fails_congr {a : A} {y y' : D → Ans} (h : ∀ d ∈ L.F a, y d = y' d) :
    S.fails a y ↔ S.fails a y' := by
  unfold fails
  rw [S.init_fixed a y y' (fun d hd _ => h d hd)]
  have : (fun t => y (L.block a (S.draw a t))) = (fun t => y' (L.block a (S.draw a t))) :=
    funext fun t => h _ (L.own a _)
  rw [this]

theorem field_scan (x : D → Ans) (a : A) : a ∈ field L.F S.fails x ↔ S.fails a x := by
  simp only [field, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, w⟩; exact (S.fails_congr hy).mp w
  · intro h; exact ⟨x, fun _ _ => rfl, h⟩

/-- The words of `Ans` as raw table entries. -/
def word : Ans ≃ Uniform2752.CarryPath.Raw :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

def split (J : Type) [Fintype J] : (J → Ans) ≃ Unit × Table (Fintype.card J) :=
  ((Equiv.arrowCongr (Fintype.equivFin J) word)).trans (Equiv.uniqueProd _ _).symm

theorem split_snd (J : Type) [Fintype J] (v : J → Ans) (k : Fin (Fintype.card J)) :
    (split J v).2 k = (v ((Fintype.equivFin J).symm k)).toFin := rfl

/-- The FreshRetry row of address `a` at old table `x`. -/
def row (a : A) (x : D → Ans) : Uniform2752.FreshRetry.Row (L.J a → Ans) ℓ where
  Prefix := Unit
  finite := inferInstance
  inhabited := ⟨()⟩
  size := Fintype.card (L.J a)
  split := split (L.J a)
  State := S.State
  address _ := (S.draw a).trans (Fintype.equivFin (L.J a)).toEmbedding
  policy _ := S.policy a
  init _ _ := S.init a x
  short _ := False

theorem install_block (a : A) (x : D → Ans) (v : L.J a → Ans) (j : L.J a) :
    (L.place a).install x v (L.block a j) = v j :=
  (L.place a).fresh x v j

theorem fails_install (a : A) (x : D → Ans) (v : L.J a → Ans) :
    S.fails a ((L.place a).install x v) ↔ (S.row a x).stops v := by
  unfold fails Uniform2752.FreshRetry.Row.stops Uniform2752.CarryPath.stops
  have hi : S.init a ((L.place a).install x v) = S.init a x :=
    S.init_fixed a _ _ fun d _ hd => install_off L a x v d hd
  rw [hi]
  have ht : (fun t => (L.place a).install x v (L.block a (S.draw a t))) =
      (fun t => BitVec.ofFin (((S.row a x).split v).2 (((S.row a x).address
        ((S.row a x).split v).1) t))) := by
    funext t
    rw [install_block]
    show v (S.draw a t) = BitVec.ofFin ((split (L.J a) v).2 ((Fintype.equivFin (L.J a)) (S.draw a t)))
    rw [split_snd, Equiv.symm_apply_apply]
  rw [ht]; rfl

def local_of (a : A) (x : D → Ans) {B : (L.J a → Ans) → Prop}
    (hB : ∀ v, B v → S.fails a ((L.place a).install x v)) : Local ℓ (L.J a) B where
  row := S.row a x
  covers v h := Or.inr ((S.fails_install a x v).mp (hB v h))
  short := by
    have h0 : pr (fun _ : L.J a → Ans => False) = 0 := by
      simp [ShrincsGolfCandidate.Match.pr]
    have hl : (0 : ℝ) ≤ (Uniform2753.CountScreen.Rates.loss ℓ : ℝ) := by
      have : (0 : ℚ) ≤ Uniform2753.CountScreen.Rates.loss ℓ := by
        unfold Uniform2753.CountScreen.Rates.loss; split <;> positivity
      exact_mod_cast this
    exact h0.le.trans hl

end Scan

/-- (a) Size: the draws embed, so the block has at least `offers` words. -/
theorem offers_le_card {A : Type} {L : RowLayout D A} {ℓ : ℕ} (S : Scan L ℓ) (a : A) :
    (data ℓ).offers ≤ Fintype.card (L.J a) := by
  simpa using Fintype.card_le_of_embedding (S.draw a)

/-- (a) Any block with at least `offers` words carries a FreshRetry row, for any policy and init. -/
def Row.ofCard {J : Type} [Fintype J] [DecidableEq J] {ℓ : ℕ} (h : (data ℓ).offers ≤ Fintype.card J)
    {St : Type} (p : Policy ℓ St) (s : St) : Uniform2752.FreshRetry.Row (J → Ans) ℓ where
  Prefix := Unit
  finite := inferInstance
  inhabited := ⟨()⟩
  size := Fintype.card J
  split := Scan.split J
  State := St
  address _ := Fin.castLEEmb h
  policy _ := p
  init _ _ := s
  short _ := False

/-- NAMED INPUT. The four row scans, one per sk. -/
structure Scans (L : SecretKey → Layout D) where
  top : ∀ sk, Scan (L sk).top 3
  suffix : ∀ sk, Scan (L sk).suffix 2
  branch : ∀ sk, Scan (L sk).branch 1
  leaf : ∀ sk, Scan (L sk).leaf 0

def witness {L : SecretKey → Layout D} (S : Scans L) (sk : SecretKey) : Witness D :=
  ⟨(S.top sk).fails, (S.suffix sk).fails, (S.branch sk).fails, (S.leaf sk).fails⟩

/-- §4 for the scan witnesses: every `Local` is proved. -/
def bounds {L : SecretKey → Layout D} (S : Scans L) : Bounds L (witness S) where
  leaf sk p x := (S.leaf sk).local_of p x fun v h => by
    have h' := (Finset.mem_filter.mp h).2.2
    obtain ⟨y, hy, w⟩ := h'
    exact ((S.leaf sk).fails_congr hy).mp w
  branch sk b x := (S.branch sk).local_of b x fun v h => ((S.branch sk).field_scan _ b).mp h
  suffix sk s x := (S.suffix sk).local_of s x fun v h => ((S.suffix sk).field_scan _ s).mp h
  top sk t x := (S.top sk).local_of t x fun v h => ((S.top sk).field_scan _ t).mp h

/-- The key law for the scan-defined 2,752 mask, with no `Bounds` input. -/
theorem law_scan (L : SecretKey → Layout D) (S : Scans L) :
    Laws (original D) (mask L (witness S)) :=
  law_mask L (witness S) (bounds S)

end
end Uniform2752.Reuse.Mask
