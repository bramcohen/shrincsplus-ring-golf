import Uniform2754HighSourceOrderedEventOrdSliceBridge2
import Uniform2754HighSourceOrderedEventOrdSliceBridge3
import Uniform2754HighSourceOrderedEventOrdRunsOfSum
import Uniform2754HighSourceOrderedEventOrdRunsOfAdm
import Uniform2754HighSourceOrderedEventOrdRunsOfRS
/-!
The three bridges specialised to Amine's run structure `nxtRS` (danieljperry-c1).  DRAFT, UNTESTED upstream (type-checked
against a local stub in which Amine's `nxtRS_eq_some`, `nxtRS_eq_some_iff_sites`, `runsOfZ_length`, `runsOf_of_full` and
`image_cc_ne_univ` are assumed with their integrated statements).  No `sorry`.  Additive, new names.

* `cstarts_eq_startsOf`, `not_isFull_of_image_ne_univ`.
* `nxtRS_spec`, `nxtRS_spec'` : the two directions of the specification of `nxtRS` used by the bridges.
* `pureZ_le_Zcyc_RS`, `lineE_le_gasZ_RS`, `pureZat_le_RS` : OrdSliceBridge, OrdSliceBridge2, OrdSliceBridge3 with `nxt = nxtRS`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem cstarts_eq_startsOf (P : Finset (ZMod 2049)) : cstarts P = startsOf P := by
  ext v
  rw [mem_cstarts, mem_startsOf]

theorem not_isFull_of_image_ne_univ {S : Finset Site} (h : S.image cc ≠ Finset.univ) : ¬ IsFull S := by
  intro hS
  apply h
  apply Finset.eq_univ_of_forall
  intro v
  obtain ⟨x, rfl⟩ := cc_surj v
  exact Finset.mem_image_of_mem cc (hS x)

/-- The specification of `nxtRS` used by the upper and forced-site bridges. -/
theorem nxtRS_spec (S : Finset Site) (l : List ℕ) (h : nxtRS S = some l) :
    S.image cc ≠ Finset.univ ∧ l.length = (cstarts (S.image cc)).card ∧
      ∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc := by
  have hnf : ¬ IsFull S := by
    intro hf
    have := (nxtRS_eq_some.1 h).1
    rw [runsOf_of_full hf] at this
    simp at this
  obtain ⟨hl, hnb⟩ := (nxtRS_eq_some_iff_sites hnf).1 h
  refine ⟨image_cc_ne_univ hnf, ?_, hnb⟩
  rw [hl, runsOfZ_length, cstarts_eq_startsOf]

/-- The converse specification of `nxtRS` used by the lower bridge. -/
theorem nxtRS_spec' (S : Finset Site) (h : S.image cc ≠ Finset.univ)
    (hnb : ∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc) :
    ∃ l, nxtRS S = some l ∧ l.length = (cstarts (S.image cc)).card := by
  have hnf : ¬ IsFull S := not_isFull_of_image_ne_univ h
  refine ⟨runsOfZ (S.image cc), (nxtRS_eq_some_iff_sites hnf).2 ⟨rfl, hnb⟩, ?_⟩
  rw [runsOfZ_length, cstarts_eq_startsOf]

theorem pureZ_le_Zcyc_RS {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v) (c : ZMod 2049) :
    pureZ (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS ≤
      ((Zcyc uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 : ℚ) : ℝ) :=
  pureZ_le_Zcyc hu hact nxtRS nxtRS_spec c

theorem lineE_le_gasZ_RS {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v) {Xi : ℝ} (hXi : 1 ≤ Xi)
    (At : Finset (ZMod 2049)) (c : ZMod 2049) :
    (((Z3 uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 0).1 : ℚ) : ℝ) ≤
      gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At nxtRS :=
  lineE_le_gasZ hu hact hXi At nxtRS nxtRS_spec' c

theorem pureZat_le_RS {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v) (x0 : Site) :
    pureZat (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS x0 ≤
      ((actQ (cc x0) * (Z3 uQ (Function.update (fun k => actQ (cc x0 + 1 + (k : ZMod 2049))) 2048 1) 2049 0).2.2 : ℚ) : ℝ) :=
  pureZat_le hu hu1 hact nxtRS nxtRS_spec x0

#print axioms nxtRS_spec
#print axioms pureZ_le_Zcyc_RS
#print axioms lineE_le_gasZ_RS
#print axioms pureZat_le_RS
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
