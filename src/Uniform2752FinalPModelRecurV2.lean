import Uniform2752FinalPModelTermV2
import Uniform2752FinalPProductReceipt

/-! Statement and proofs; built by the lead before landing.

Change (weight scale): `roundOffers` takes `⌈wt⌉` for the item weight; the exact weights are the
generator's scaled integers `2^20 * weight * share * part`.

New module (no old counterpart in the old work): the recursion clause `Model.recur` of the
version-2 cost page `CstPhysV2`, against the ROUNDED offers (R1), with the rounded offers pinned
to the exact ones (R3), and the same-site clause of `Pinned4` (`hsame4` of `pinned4Transfer`).
Statement first:
* `roundOffers Oe` (R3): payment `⌈exactPayment⌉`, and each item's weight `⌈wt⌉` (the exact weight is already scaled by
  `2^20`, like the payment: `Oe.wt = 2^20 * weight * share * part`), with `shift` and `succ` unchanged (the rounding of `generators/CandidateProduct.py:240-271`).
  Pinning `O = roundOffers Oexact` is what makes `rootCost` non-vacuous.
* `OffersOK q Oe`: the exact offers at supported states are nonnegative and lead to supported
  successors with nonnegative outcome weights (the `wt` clause of `Product.Receipt`).
* `cstPhysV2_nonneg`: under `OffersOK`, `0 <= CstPhysV2 k q Oe j s r` at supported `(j, s)`.
* `stepSum_dom`: a step sum with a smaller payment and items dominated item by item (smaller
  weight, same shift, same successors) is smaller, for a page that is nonnegative at the
  successors.
* `modelRecurV2` (R1): `Product.Model q (roundOffers Oe) G (CstPhysV2 k q Oe)` from the terminal
  hypotheses `hG0`, `hGV2` of `cstPhysV2_term` and `OffersOK q Oe`; its `recur` clause is
  `CstPhysV2_step` followed by `stepSum_dom`.
* `Pinned4P k z j p S` and `Pinned4P.hsame4`: `Pinned4` together with the depth-4 prefix `p`
  (every element has root `p.1` and first four directions `p.2`); then all elements of `S` have
  the same site at depth 4 (`Reentry.position`, `Reentry.canonical`).
The hypotheses are jointly satisfiable: `OffersOK` holds for the zero offers (empty item lists,
payment `0`) and `hG0`, `hGV2` for a large `G`, as for `cstPhysV2_term`; `Pinned4P` for a single
off-root helper with its own prefix. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section

def roundOffers (Oe : ExactOffers) : Offers where
  payment j s := ((⌈Oe.exactPayment j s⌉ : ℤ) : ℚ)
  items j s := (Oe.exactItems j s).map fun it =>
    { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) }

def OffersOK (q : ℕ) (Oe : ExactOffers) : Prop :=
  ∀ j, j < 11 → ∀ s, Supported q j s →
    0 ≤ Oe.exactPayment j s ∧ ∀ it ∈ Oe.exactItems j s,
      0 ≤ it.wt ∧ ∀ p ∈ it.succ, Supported q (j + 1) p.1 ∧ ∀ ν, 0 ≤ p.2 ν

theorem value_nonneg {V : Page} (j r : ℕ) (a : Item) (hw : 0 ≤ a.wt)
    (hE : ∀ pp ∈ a.succ, ∀ ν, 0 ≤ pp.2 ν)
    (hV : ∀ pp ∈ a.succ, ∀ r', r' ≤ 48 → 0 ≤ V j pp.1 r') :
    0 ≤ (a.succ.map fun p => laneMix V j p.1 r a.shift p.2).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hx
  unfold laneMix
  refine add_nonneg (mul_nonneg (hE pp hpp 0) (hV pp hpp 0 (by norm_num)))
    (Finset.sum_nonneg fun ν _ => mul_nonneg (hE pp hpp _) (hV pp hpp _ (cl_le _ _)))

theorem value_dom {V : Page} (j r : ℕ) {a b : Item}
    (hab : a.wt ≤ b.wt ∧ a.shift = b.shift ∧ a.succ = b.succ)
    (hw : 0 ≤ a.wt) (hE : ∀ pp ∈ a.succ, ∀ ν, 0 ≤ pp.2 ν)
    (hV : ∀ pp ∈ a.succ, ∀ r', r' ≤ 48 → 0 ≤ V j pp.1 r') :
    a.value V j r ≤ b.value V j r := by
  obtain ⟨hwt, hs, hu⟩ := hab
  unfold Item.value
  rw [← hu, ← hs]
  exact mul_le_mul_of_nonneg_right hwt (value_nonneg j r a hw hE hV)

theorem values_dom {V : Page} (j r : ℕ) {its its' : List Item}
    (h : List.Forall₂ (fun a b => a.wt ≤ b.wt ∧ a.shift = b.shift ∧ a.succ = b.succ) its its') :
    (∀ a ∈ its, 0 ≤ a.wt ∧ (∀ pp ∈ a.succ, ∀ ν, 0 ≤ pp.2 ν) ∧
      ∀ pp ∈ a.succ, ∀ r', r' ≤ 48 → 0 ≤ V j pp.1 r') →
    (its.map (Item.value V j r)).sum ≤ (its'.map (Item.value V j r)).sum := by
  induction h with
  | nil => intro _; simp
  | @cons a b as bs hab _ ih =>
    intro hn
    simp only [List.map_cons, List.sum_cons]
    have ha := hn a (List.mem_cons_self ..)
    exact add_le_add (value_dom j r hab ha.1 ha.2.1 ha.2.2)
      (ih fun x hx => hn x (List.mem_cons_of_mem _ hx))

theorem stepSum_dom {V : Page} (j r : ℕ) {p p' : ℚ} (hp : p ≤ p') {its its' : List Item}
    (h : List.Forall₂ (fun a b => a.wt ≤ b.wt ∧ a.shift = b.shift ∧ a.succ = b.succ) its its')
    (hn : ∀ a ∈ its, 0 ≤ a.wt ∧ (∀ pp ∈ a.succ, ∀ ν, 0 ≤ pp.2 ν) ∧
      ∀ pp ∈ a.succ, ∀ r', r' ≤ 48 → 0 ≤ V j pp.1 r') :
    stepSum V j r p its ≤ stepSum V j r p' its' := by
  unfold stepSum
  exact add_le_add hp (values_dom j r h hn)

theorem forall2_round (l : List Item) :
    List.Forall₂ (fun a b => a.wt ≤ b.wt ∧ a.shift = b.shift ∧ a.succ = b.succ) l
      (l.map fun it => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) }) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a as ih =>
    refine List.Forall₂.cons ⟨?_, rfl, rfl⟩ ih
    exact Int.le_ceil _

theorem rawCstPhysV2_nonneg (k : Fin 3) (q j : ℕ) (s : Mix.State) (r : ℕ) :
    0 ≤ rawCstPhysV2 k q j s r := by
  unfold rawCstPhysV2
  split_ifs
  · exact mul_nonneg (by positivity) (NNRat.coe_nonneg _)
  · exact le_rfl

theorem cstPhysV2_nonneg (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (hO : OffersOK q Oe) :
    ∀ m j, j + m = 11 → ∀ s, Supported q j s → ∀ r, 0 ≤ CstPhysV2 k q Oe j s r := by
  intro m
  induction m with
  | zero =>
    intro j hj s _ r
    have : j = 11 := by omega
    subst this
    rw [CstPhysV2_eleven]
    exact rawCstPhysV2_nonneg k q 11 s r
  | succ m ih =>
    intro j hj s hs r
    have hj11 : j < 11 := by omega
    by_cases hr : r ≤ 48
    · have hstep := CstPhysV2_step k q Oe hj11 s hr
      obtain ⟨hpay, hit⟩ := hO j hj11 s hs
      have hnext := ih (j + 1) (by omega)
      have hS : 0 ≤ stepSum (CstPhysV2 k q Oe) (j + 1) r (Oe.exactPayment j s)
          (Oe.exactItems j s) := by
        unfold stepSum
        refine add_nonneg hpay (List.sum_nonneg ?_)
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hw, hsucc⟩ := hit a ha
        unfold Item.value
        exact mul_nonneg hw (value_nonneg (j + 1) r a hw (fun pp hpp ν => (hsucc pp hpp).2 ν)
          (fun pp hpp r' _ => hnext pp.1 (hsucc pp hpp).1 r'))
      rw [← hstep] at hS
      exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℚ) < 2 ^ 68)).mp hS
    · unfold CstPhysV2
      split_ifs with h11
      · rcases hrem : 11 - j with _ | rem
        · omega
        · unfold cstPhysV2Aux
          simp [hr]
      · exact le_rfl

theorem modelRecurV2 (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (hO : OffersOK q Oe)
    (G : Mix.State → ℕ → ℚ)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (hGV2 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      ∀ w : WitnessV2 k q 11, validWitnessV2 k q 11 s w →
        (2 : ℚ) ^ 40 * rho ^ witnessNPend w *
          (∑ a ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun c =>
            Moment.fee (laneTheta q s.k r)
              ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c))) ≤
          (witnessDen k w : ℚ) * G s r) :
    Model q (roundOffers Oe) G (CstPhysV2 k q Oe) := by
  refine ⟨cstPhysV2_term k q Oe G hG0 hGV2, ?_⟩
  intro j hj s hs r hr
  rw [CstPhysV2_step k q Oe hj s hr]
  obtain ⟨hpay, hit⟩ := hO j hj s hs
  have hnext := cstPhysV2_nonneg k q Oe hO (11 - (j + 1)) (j + 1) (by omega)
  refine stepSum_dom (j + 1) r (Int.le_ceil _) (forall2_round _) ?_
  intro a ha
  obtain ⟨hw, hsucc⟩ := hit a ha
  exact ⟨hw, fun pp hpp ν => (hsucc pp hpp).2 ν,
    fun pp hpp r' _ => hnext pp.1 (hsucc pp hpp).1 r'⟩

/-- `Pinned4` with the depth-4 prefix `p` carried, as in `CoupledPair4`. -/
def Pinned4P (k : Fin 3) (z : Reentry.Core k) (j : ℕ) (p : Reentry.Prefix4 k)
    (S : Finset (Reentry.Core k)) : Prop :=
  Pinned4 k z j S ∧ ∀ x ∈ S, x.1 = p.1 ∧ Reentry.read (Reentry.routeOf k x) 0 4 = p.2

theorem Pinned4P.pinned4 {k : Fin 3} {z : Reentry.Core k} {j : ℕ} {p : Reentry.Prefix4 k}
    {S : Finset (Reentry.Core k)} (h : Pinned4P k z j p S) : Pinned4 k z j S := h.1

theorem Pinned4P.hsame4 {k : Fin 3} {z : Reentry.Core k} {j : ℕ} {p : Reentry.Prefix4 k}
    {S : Finset (Reentry.Core k)} (h : Pinned4P k z j p S) :
    ∀ x ∈ S, ∀ y ∈ S, (Reentry.routeOf k x).site 4 = (Reentry.routeOf k y).site 4 := by
  intro x hx y hy
  apply Fin.ext
  have hx' := Reentry.position (Reentry.routeOf k x) 0 4
  have hy' := Reentry.position (Reentry.routeOf k y) 0 4
  rw [Nat.zero_add] at hx' hy'
  rw [hx', hy', (Reentry.canonical k).1 x, (Reentry.canonical k).1 y, (h.2 x hx).1, (h.2 y hy).1,
    (h.2 x hx).2, (h.2 y hy).2]

#print axioms stepSum_dom
#print axioms cstPhysV2_nonneg
#print axioms modelRecurV2
#print axioms Pinned4P.hsame4
end
end Uniform2754.ChainDetailed.Product
