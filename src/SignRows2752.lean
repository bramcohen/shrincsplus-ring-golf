import Uniform2752PhysSelect
import Uniform2752PhysVisit

/-!
Step 1 of `docs/reduction/SignerRowsCover2752.md` (image-free): the four rows of a paid visit.

* **Lemma B** (`fresh_unshared`, `shared_tail`, `shared_upper`): which stage regions of a selectable
  place were reached by an earlier record. `Shares k p q` is agreement at the stage-`k` address
  (`d`, `(c,d)`, `(b,c,d)`, `p` at `k = 3, 2, 1, 0`, as `PhysSelect.addrEq`), and a record
  `(q, s)` reached stage `k` when `idx s ≤ k` (the paid path runs HT2, HT1, HT0, owner). For a
  fresh place no record shares any of its addresses. At stratum `i` no record shares an address of
  a stage `k ≤ i`, and one record shares every address above `i` and passed all those stages.
* **The blocks** (`blocks`): `(Q → W) ≃ B₃ × B₂ × B₁ × B₀` along four regions, the rest of `Q`
  going into `B₃`.
* **Packaging** (`Staged`, `Staged.visit`): stage debits and outcomes given as functions of the
  redraw, each depending only on the regions of its own and earlier stages (RC Lemma A), are a
  `Visit4` over the blocks: `v.attempt (blocks ω) = S.attempt ω`.
-/
set_option autoImplicit false

namespace Uniform2752.SignRows
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Uniform2754.Calls.Retry (Attempt)
open Uniform2752.PhysVisit (Visit4)
open Uniform2752.PhysSelect (excluded stratum addrEq)

/-! ### Lemma B -/

/-- The stage index in physical order: owner 0, HT0 1, HT1 2, HT2 3. -/
def idx : Stage → ℕ
  | .owner => 0
  | .first => 1
  | .second => 2
  | .third => 3

/-- Agreement at the stage-`k` address. -/
def Shares : ℕ → Place → Place → Prop
  | 0, p, q => p = q
  | 1, p, q => p.2 = q.2
  | 2, p, q => p.2.2 = q.2.2
  | _, p, q => p.2.2.2 = q.2.2.2

theorem shares_up {p q : Place} : ∀ {k k' : ℕ}, Shares k p q → k ≤ k' → Shares k' p q
  | 0, 0, h, _ => h
  | 0, 1, h, _ => by subst h; exact rfl
  | 0, 2, h, _ => by subst h; exact rfl
  | 0, _+3, h, _ => by subst h; exact rfl
  | 1, 1, h, _ => h
  | 1, 2, h, _ => show p.2.2 = q.2.2 from congrArg Prod.snd (show p.2 = q.2 from h)
  | 1, _+3, h, _ => show p.2.2.2 = q.2.2.2 from congrArg (fun x => x.2.2) (show p.2 = q.2 from h)
  | 2, 2, h, _ => h
  | 2, _+3, h, _ => show p.2.2.2 = q.2.2.2 from congrArg Prod.snd (show p.2.2 = q.2.2 from h)
  | _+3, _+3, h, _ => h
  | 1, 0, _, h | 2, 0, _, h | 2, 1, _, h | _+3, 0, _, h | _+3, 1, _, h | _+3, 2, _, h => by omega

theorem addrEq_iff (s : Stage) (p q : Place) : addrEq s p q ↔ Shares (idx s) p q := by
  cases s <;> exact Iff.rfl

/-- The region of `p` at stage `k` was reached by an earlier record. -/
def Reached (fs : History Place) (k : ℕ) (p : Place) : Prop :=
  ∃ f ∈ fs, idx f.2 ≤ k ∧ Shares k p f.1

/-- **Fresh**: no record shares any address of `p`. -/
theorem fresh_unshared {fs : History Place} {p : Place} (h : stratum fs p = none) :
    ∀ k, ∀ f ∈ fs, ¬ Shares k p f.1 := by
  intro k f hf sh
  unfold stratum at h
  have d : p.2.2.2 = f.1.2.2.2 := shares_up (k' := k + 3) sh (by omega)
  split_ifs at h with h0 h1 h2
  exact h2 ⟨f, hf, d⟩

theorem fresh_unreached {fs : History Place} {p : Place} (h : stratum fs p = none) (k : ℕ) :
    ¬ Reached fs k p :=
  fun ⟨f, hf, _, sh⟩ => fresh_unshared h k f hf sh

/-- **The fresh tail of a shared place**: at stratum `i`, no record shares an address of a stage
`k ≤ i`. -/
theorem shared_tail {fs : History Place} {p : Place} {i : ℕ} (ex : ¬ excluded fs p)
    (h : stratum fs p = some i) : ∀ k ≤ i, ∀ f ∈ fs, ¬ Shares k p f.1 := by
  intro k hk f hf sh
  have own : ∀ g ∈ fs, ¬ p = g.1 := fun g hg e =>
    ex ⟨g, hg, (addrEq_iff _ _ _).mpr (shares_up (k := 0) e (Nat.zero_le _))⟩
  unfold stratum at h
  split_ifs at h with h0 h1 h2 <;> cases h
  · have : k = 0 := by omega
    subst this
    exact own f hf sh
  · exact h0 ⟨f, hf, shares_up (k' := 1) sh hk⟩
  · exact h1 ⟨f, hf, shares_up (k' := 2) sh hk⟩

theorem shared_unreached {fs : History Place} {p : Place} {i : ℕ} (ex : ¬ excluded fs p)
    (h : stratum fs p = some i) (k : ℕ) (hk : k ≤ i) : ¬ Reached fs k p :=
  fun ⟨f, hf, _, sh⟩ => shared_tail ex h k hk f hf sh

/-- **The replayed stages of a shared place**: at stratum `i < 3`, one record shares every address
above `i` and failed at a stage `≤ i`, so it passed every stage above `i`. -/
theorem shared_upper {fs : History Place} {p : Place} {i : ℕ} (ex : ¬ excluded fs p)
    (h : stratum fs p = some i) :
    i < 3 ∧ ∃ f ∈ fs, idx f.2 ≤ i ∧ ∀ k, i < k → Shares k p f.1 := by
  obtain ⟨lt, f, hf, sh⟩ := Uniform2752.PhysSelect.stratum_shares fs h
  have up : Shares (i+1) p f.1 := by
    match i, lt, sh with
    | 0, _, sh => exact sh
    | 1, _, sh => exact sh
    | 2, _, sh => exact sh
  refine ⟨lt, f, hf, ?_, fun k hk => shares_up up hk⟩
  by_contra big
  exact ex ⟨f, hf, (addrEq_iff _ _ _).mpr (shares_up up (by omega))⟩

/-! ### The blocks -/

section Blocks
variable {Q W : Type} [DecidableEq Q] (R₂ R₁ R₀ : Finset Q)

/-- The block a query goes to: the owner region, then HT0, then HT1; everything else (the HT2
region and the unread rest) in the HT2 block. -/
def cls (q : Q) : ℕ := if q ∈ R₀ then 0 else if q ∈ R₁ then 1 else if q ∈ R₂ then 2 else 3

abbrev Blk (i : ℕ) (W : Type) := {q // cls R₂ R₁ R₀ q = i} → W

theorem cls_le (q : Q) : cls R₂ R₁ R₀ q ≤ 3 := by unfold cls; split_ifs <;> omega

/-- **The four blocks.** -/
def blocks : (Q → W) ≃ Blk R₂ R₁ R₀ 3 W × Blk R₂ R₁ R₀ 2 W × Blk R₂ R₁ R₀ 1 W × Blk R₂ R₁ R₀ 0 W where
  toFun ω := (fun x => ω x.1, fun x => ω x.1, fun x => ω x.1, fun x => ω x.1)
  invFun b q :=
    if h0 : cls R₂ R₁ R₀ q = 0 then b.2.2.2 ⟨q, h0⟩ else
    if h1 : cls R₂ R₁ R₀ q = 1 then b.2.2.1 ⟨q, h1⟩ else
    if h2 : cls R₂ R₁ R₀ q = 2 then b.2.1 ⟨q, h2⟩ else
    b.1 ⟨q, by have := cls_le R₂ R₁ R₀ q; omega⟩
  left_inv ω := by
    funext q
    dsimp only
    split_ifs <;> rfl
  right_inv b := by
    obtain ⟨b3, b2, b1, b0⟩ := b
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext ⟨q, hq⟩ <;> dsimp only <;>
      simp only [hq, reduceCtorEq, dite_false, dite_true, OfNat.ofNat_ne_zero,
        OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.succ_ne_self]

variable {R₂ R₁ R₀}

theorem symm_apply_of (b : Blk R₂ R₁ R₀ 3 W × Blk R₂ R₁ R₀ 2 W × Blk R₂ R₁ R₀ 1 W × Blk R₂ R₁ R₀ 0 W)
    (q : Q) :
    (blocks R₂ R₁ R₀).symm b q =
      if h0 : cls R₂ R₁ R₀ q = 0 then b.2.2.2 ⟨q, h0⟩ else
      if h1 : cls R₂ R₁ R₀ q = 1 then b.2.2.1 ⟨q, h1⟩ else
      if h2 : cls R₂ R₁ R₀ q = 2 then b.2.1 ⟨q, h2⟩ else
      b.1 ⟨q, by have := cls_le R₂ R₁ R₀ q; omega⟩ := rfl

end Blocks

/-! ### Packaging stage functions as a `Visit4` -/

section Staged
variable {Q W H : Type} [DecidableEq Q] [Inhabited W]

/-- A function of the redraw that only reads `S`. -/
def Reads {X : Type} (S : Set Q) (F : (Q → W) → X) : Prop :=
  ∀ ω ω', (∀ q ∈ S, ω q = ω' q) → F ω = F ω'

/-- The stage debits and outcomes of one attempt, as functions of the redraw. -/
structure Staged (Q W H : Type) where
  d3 : (Q → W) → ℕ
  ok3 : (Q → W) → Bool
  d2 : (Q → W) → ℕ
  ok2 : (Q → W) → Bool
  d1 : (Q → W) → ℕ
  ok1 : (Q → W) → Bool
  d0 : (Q → W) → ℕ
  ok0 : (Q → W) → Bool
  back : (Q → W) → H

namespace Staged
variable (S : Staged Q W H)

def body (ω : Q → W) : ℕ :=
  S.d3 ω + if S.ok3 ω then S.d2 ω + if S.ok2 ω then S.d1 ω + if S.ok1 ω then
    S.d0 ω + if S.ok0 ω then 154 else 0 else 0 else 0 else 0

def issued (ω : Q → W) : Bool := S.ok3 ω && S.ok2 ω && S.ok1 ω && S.ok0 ω

/-- The attempt the image makes on the redraw `ω`. -/
def attempt (ω : Q → W) : Attempt H := ⟨S.body ω, if S.issued ω then none else some (S.back ω)⟩

/-- RC Lemma A, as hypotheses: stage `k` reads only the regions of stages `≥ k`. -/
structure Ordered (R₃ R₂ R₁ R₀ : Finset Q) : Prop where
  d3 : Reads (↑R₃) S.d3
  ok3 : Reads (↑R₃) S.ok3
  d2 : Reads (↑R₃ ∪ ↑R₂) S.d2
  ok2 : Reads (↑R₃ ∪ ↑R₂) S.ok2
  d1 : Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁) S.d1
  ok1 : Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁) S.ok1

/-- The regions are pairwise disjoint (image fact (I3)). -/
structure Apart (R₃ R₂ R₁ R₀ : Finset Q) : Prop where
  d32 : Disjoint R₃ R₂
  d31 : Disjoint R₃ R₁
  d30 : Disjoint R₃ R₀
  d21 : Disjoint R₂ R₁
  d20 : Disjoint R₂ R₀
  d10 : Disjoint R₁ R₀

variable {R₃ R₂ R₁ R₀ : Finset Q}

theorem cls3 (ap : Apart R₃ R₂ R₁ R₀) {q : Q} (h : q ∈ R₃) : cls R₂ R₁ R₀ q = 3 := by
  unfold cls
  rw [if_neg (Finset.disjoint_left.mp ap.d30 h), if_neg (Finset.disjoint_left.mp ap.d31 h),
    if_neg (Finset.disjoint_left.mp ap.d32 h)]

theorem cls2 (ap : Apart R₃ R₂ R₁ R₀) {q : Q} (h : q ∈ R₂) : cls R₂ R₁ R₀ q = 2 := by
  unfold cls
  rw [if_neg (Finset.disjoint_left.mp ap.d20 h), if_neg (Finset.disjoint_left.mp ap.d21 h),
    if_pos h]

theorem cls1 (ap : Apart R₃ R₂ R₁ R₀) {q : Q} (h : q ∈ R₁) : cls R₂ R₁ R₀ q = 1 := by
  unfold cls
  rw [if_neg (Finset.disjoint_left.mp ap.d10 h), if_pos h]

/-- The redraw rebuilt from the blocks of the stages `≥ k`, defaults below. -/
def up3 (b : Blk R₂ R₁ R₀ 3 W) : Q → W := (blocks R₂ R₁ R₀).symm (b, default, default, default)
def up2 (b3 : Blk R₂ R₁ R₀ 3 W) (b2 : Blk R₂ R₁ R₀ 2 W) : Q → W :=
  (blocks R₂ R₁ R₀).symm (b3, b2, default, default)
def up1 (b3 : Blk R₂ R₁ R₀ 3 W) (b2 : Blk R₂ R₁ R₀ 2 W) (b1 : Blk R₂ R₁ R₀ 1 W) : Q → W :=
  (blocks R₂ R₁ R₀).symm (b3, b2, b1, default)

theorem up3_eq (ap : Apart R₃ R₂ R₁ R₀) (ω : Q → W) :
    ∀ q ∈ (↑R₃ : Set Q), ω q = up3 (R₂ := R₂) (R₁ := R₁) (R₀ := R₀) (blocks R₂ R₁ R₀ ω).1 q := by
  intro q hq
  have c := cls3 ap hq
  rw [up3, symm_apply_of, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  rfl

theorem up2_eq (ap : Apart R₃ R₂ R₁ R₀) (ω : Q → W) :
    ∀ q ∈ (↑R₃ ∪ ↑R₂ : Set Q),
      ω q = up2 (blocks R₂ R₁ R₀ ω).1 (blocks R₂ R₁ R₀ ω).2.1 q := by
  intro q hq
  rcases hq with hq | hq
  · have c := cls3 ap hq
    rw [up2, symm_apply_of, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    rfl
  · have c := cls2 ap hq
    rw [up2, symm_apply_of, dif_neg (by omega), dif_neg (by omega), dif_pos c]
    rfl

theorem up1_eq (ap : Apart R₃ R₂ R₁ R₀) (ω : Q → W) :
    ∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ : Set Q),
      ω q = up1 (blocks R₂ R₁ R₀ ω).1 (blocks R₂ R₁ R₀ ω).2.1 (blocks R₂ R₁ R₀ ω).2.2.1 q := by
  intro q hq
  rcases hq with (hq | hq) | hq
  · have c := cls3 ap hq
    rw [up1, symm_apply_of, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    rfl
  · have c := cls2 ap hq
    rw [up1, symm_apply_of, dif_neg (by omega), dif_neg (by omega), dif_pos c]
    rfl
  · have c := cls1 ap hq
    rw [up1, symm_apply_of, dif_neg (by omega), dif_pos c]
    rfl

/-- The `Visit4` over the blocks. -/
def visit : Visit4 (Blk R₂ R₁ R₀ 3 W) (Blk R₂ R₁ R₀ 2 W) (Blk R₂ R₁ R₀ 1 W) (Blk R₂ R₁ R₀ 0 W) H where
  d3 b3 := S.d3 (up3 b3)
  ok3 b3 := S.ok3 (up3 b3)
  d2 b3 b2 := S.d2 (up2 b3 b2)
  ok2 b3 b2 := S.ok2 (up2 b3 b2)
  d1 b3 b2 b1 := S.d1 (up1 b3 b2 b1)
  ok1 b3 b2 b1 := S.ok1 (up1 b3 b2 b1)
  d0 b3 b2 b1 b0 := S.d0 ((blocks R₂ R₁ R₀).symm (b3, b2, b1, b0))
  ok0 b3 b2 b1 b0 := S.ok0 ((blocks R₂ R₁ R₀).symm (b3, b2, b1, b0))
  back q := S.back ((blocks R₂ R₁ R₀).symm q)

/-- **The four-block product (d)**: an ordered staged attempt is a `Visit4` attempt over the
blocks. -/
theorem visit_attempt (ord : S.Ordered R₃ R₂ R₁ R₀) (ap : Apart R₃ R₂ R₁ R₀) (ω : Q → W) :
    (S.visit (R₂ := R₂) (R₁ := R₁) (R₀ := R₀)).attempt (blocks R₂ R₁ R₀ ω) = S.attempt ω := by
  have e3 := ord.d3 _ _ (up3_eq ap ω)
  have o3 := ord.ok3 _ _ (up3_eq ap ω)
  have e2 := ord.d2 _ _ (up2_eq ap ω)
  have o2 := ord.ok2 _ _ (up2_eq ap ω)
  have e1 := ord.d1 _ _ (up1_eq ap ω)
  have o1 := ord.ok1 _ _ (up1_eq ap ω)
  simp only [Visit4.attempt, Visit4.body, Visit4.issued, visit, attempt, body, issued,
    ← e3, ← o3, ← e2, ← o2, ← e1, ← o1, Prod.mk.eta, Equiv.symm_apply_apply]
  rfl

end Staged
end Staged

end Uniform2752.SignRows
