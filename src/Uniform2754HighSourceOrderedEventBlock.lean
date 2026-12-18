import Uniform2754HighSourceOrderedEventDayCover
import Uniform2754HighSourceOrderedEventPattern
/-!
One block, end to end (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

`realBlock_le` : the real conditional probability of the block event (the cost's block slice `BlockValid`, weighted by a continuation `F` of the end statuses) in the box `H` is at most the evaluator's
`kerEvalP Rd pd F' C (Lh Rw patW s0)`, with `patW = patLaw`.  The chain of inequalities is
  real ≤ Pb   (`dayCover_hPb`, hypothesis `hcone : ConeCounted`)
       = BucketLawP sum   (`bucketLawP_of_box`)
       ≤ kerEvalP   (`eventBlockDominance`).
Open inputs, all hypotheses: `hcone` (or `TwoPins` + `PinRecorded`, `coneCounted_of_leaves`), the row bounds `hb` of the helper processes, the route-only entry events `hHi`, the process readout `hout`, the cover bound `hcover`, positivity `hPos`.

* `outU_eq_bhist` : the uniform readout is the day-4 readout of the b-process history.
* `law_of_process` : `P(Hi, out = z) = ∑_pat ∑_h M_4^pat(h) ptInd z ...` for a partition of `Hi` into pattern processes.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

theorem outU_eq_bhist (y : Ticket) :
    outU k x t0 PS y = ⟨(bhist k x t0 PS y 4).1, (bhist k x t0 PS y 4).2⟩ := by
  classical
  have h1 : (fun d : Fin 4 => decide (resolves k x y (t0 + d.val))) = (bhist k x t0 PS y 4).1 := by
    funext d
    have hd : d.val < 4 := d.isLt
    simp [bhist, hist, hd]
  unfold outU
  rw [h1]
  rfl

/-- On the target's site at `t0` the companion status at day 4 is the b-process status. -/
theorem hist_stat_eq_stB (y : Ticket) (h0 : onS k x y t0) :
    (hist k x t0 y 4).2 = stB k x t0 PS y 4 := by
  classical
  have h' : ((Event.path k y).site (t0 + 4) = (Event.path k x).site (t0 + 4)) ↔ onS k x y (t0 + 4) :=
    Iff.rfl
  show (if (Event.path k y).site (t0 + 4) = (Event.path k x).site (t0 + 4) then St.c else St.x) =
    stB k x t0 PS y 4
  unfold stB
  by_cases h : onS k x y (t0 + 4)
  · rw [if_pos (h'.mpr h), if_pos h]
  · have hex : ∃ j, j < 4 ∧ onS k x y (t0 + j) := ⟨0, by omega, by simpa using h0⟩
    rw [if_neg (fun e => h (h'.mp e)), if_neg h, if_pos hex]

/-- The readout of a helper on the target's site at `t0` is the companion readout (`hout` for `compData`). -/
theorem outU_eq_hist (y : Ticket) (h0 : onS k x y t0) :
    outU k x t0 PS y = ⟨(hist k x t0 y 4).1, (hist k x t0 y 4).2⟩ := by
  rw [outU_eq_bhist k x t0 PS y]
  show (⟨(hist k x t0 y 4).1, stB k x t0 PS y 4⟩ : RE) = ⟨(hist k x t0 y 4).1, (hist k x t0 y 4).2⟩
  rw [hist_stat_eq_stB k x t0 PS y h0]

theorem law_of_process {A : Type} [Fintype A] {Hh : Pat → Type} [∀ pat, Fintype (Hh pat)]
    [∀ pat, DecidableEq (Hh pat)] (Hi : A → Prop) (patOf' : A → Pat) (out : A → RE)
    (D : ∀ pat, CondData A (Hh pat)) (hW : ∀ pat y, (D pat).W y ↔ Hi y ∧ patOf' y = pat)
    (hout : ∀ pat y, (D pat).W y →
      out y = ⟨(D pat).pre ((D pat).hist 4 y), (D pat).stat ((D pat).hist 4 y)⟩) (z : RE) :
    probability (fun y => Hi y ∧ out y = z) =
      ∑ pat, ∑ h, (D pat).M 4 h * ptInd z ((D pat).pre h) ((D pat).stat h) := by
  classical
  have hp := prob_partition (fun y => Hi y ∧ out y = z) patOf' (fun _ => True)
  have e1 : probability (fun y => Hi y ∧ out y = z) =
      ∑ pat : Pat, probability (fun y => (D pat).W y ∧ out y = z) := by
    calc probability (fun y => Hi y ∧ out y = z)
        = probability (fun y => (Hi y ∧ out y = z) ∧ True) := prob_congr fun y => by tauto
      _ = ∑ pat : Pat, (if True then probability (fun y => (Hi y ∧ out y = z) ∧ patOf' y = pat) else 0) :=
          hp.symm
      _ = _ := Finset.sum_congr rfl fun pat _ => by
          rw [if_pos trivial]
          exact prob_congr fun y => by rw [hW pat y]; tauto
  rw [e1]
  refine Finset.sum_congr rfl fun pat _ => ?_
  have hp2 := prob_partition (fun y => (D pat).W y) (fun y => (D pat).hist 4 y)
    (fun h => (⟨(D pat).pre h, (D pat).stat h⟩ : RE) = z)
  have e2 : probability (fun y => (D pat).W y ∧ out y = z) =
      probability (fun y => (D pat).W y ∧
        (⟨(D pat).pre ((D pat).hist 4 y), (D pat).stat ((D pat).hist 4 y)⟩ : RE) = z) :=
    prob_congr fun y => ⟨fun h => ⟨h.1, by rw [← hout pat y h.1]; exact h.2⟩,
      fun h => ⟨h.1, by rw [hout pat y h.1]; exact h.2⟩⟩
  rw [e2, ← hp2]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold CondData.M ptInd
  by_cases hc : (⟨(D pat).pre h, (D pat).stat h⟩ : RE) = z
  · rw [if_pos hc, if_pos hc, mul_one]
  · rw [if_neg hc, if_neg hc, mul_zero]

/-- **One block, end to end.** -/
theorem realBlock_le {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (s0 : Fin q → St) (zc : RE)
    (hcover : CoverBounds C (fun z => if z = zc then 1 else 0))
    (H : Fin q → Ticket → Prop) (hHi : ∀ i y y', y.1 = y'.1 → (H i y ↔ H i y'))
    (hPos : ∀ i, 0 < probability (H i))
    (hcone : ConeCounted k x t0 PS Rd pd H)
    {Hp : Fin q → Pat → Type} [∀ i pat, Fintype (Hp i pat)] [∀ i pat, DecidableEq (Hp i pat)]
    (D : ∀ i pat, CondData Ticket (Hp i pat))
    (hR : ∀ i pat, (Rw i pat).Good)
    (hb : ∀ i pat, TrueStepBounds (D i pat).step (Rw i pat) pat)
    (h0 : ∀ i pat, Hp i pat) (hs : ∀ i pat, (D i pat).stat (h0 i pat) = s0 i)
    (hpre : ∀ i pat, (D i pat).pre (h0 i pat) = emptyRes)
    (h0W : ∀ i pat y, (D i pat).W y → (D i pat).hist 0 y = h0 i pat)
    (hW : ∀ i pat y, (D i pat).W y ↔ H i y ∧ patOf x t0 y = pat)
    (hout : ∀ i pat y, (D i pat).W y →
      outU k x t0 PS y = ⟨(D i pat).pre ((D i pat).hist 4 y), (D i pat).stat ((D i pat).hist 4 y)⟩) :
    avg (fun b : Bucket q => Masks.ind (history H b ∧ BlockValid k x t0 Rd b) *
        F (fun i => (outU k x t0 PS (b i)).e)) / ∏ i, probability (H i) ≤
      kerEvalP (q := q) Rd pd F' C (Lh Rw (patLaw x t0) s0) := by
  obtain ⟨hPb, hle⟩ := dayCover_hPb k x t0 PS Rd pd F hF0 H hcone zc hPos
  refine hle.trans ?_
  have hbox := bucketLawP_of_box Rd pd F C H (outU k x t0 PS) zc hcover hPos _ hPb
  refine eventBlockDominance Rd pd F F' hF hF0 C hC Rw (patLaw x t0) (patLaw_nonneg x t0) s0 _ _
    H D hR hb h0 hs hpre h0W hPos ?_ ?_ hbox
  · intro i pat
    exact hw_of_route x t0 (H i) (hHi i) (D i pat).W pat (hW i pat)
  · intro i z
    show probability (fun y => H i y ∧ outU k x t0 PS y = z) / probability (H i) = _
    rw [law_of_process (H i) (patOf x t0) (outU k x t0 PS) (D i) (hW i) (hout i) z]

#print axioms law_of_process
#print axioms realBlock_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
