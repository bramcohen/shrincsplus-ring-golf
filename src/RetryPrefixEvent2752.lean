import RetryPrefixLoop2752

/-! A prefix-weighted bound for events in an eager random-oracle execution,
including exhaustion of the seeded honest loop itself. -/

namespace Uniform2752.RetryPrefix
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752.Loop (Job History)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

variable {D : Finset Query} {fuel slots : ℕ}
variable {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState)

/-- Eligibility can omit an exceptional shared-key event. Its indicator
must itself be a legal prefix for the proposed refresh relation. -/
def initial (eligible : Hash → Prop) (x : Env D fuel) : ℝ :=
  if eligible (hide s (extend D ∅ x.1)) then 1 else 0

variable {α : Type} (p : OracleComp HashSpec α) (bad : α → Prop)
    (eligible : Hash → Prop)

/-- Keep both components of the average. Salt locality is needed for
the actual table, before splitting the salt stream. -/
theorem event_le_failed (sub : pool s ⊆ D)
    (covers : footprint (liftM p : OracleComp World α) ⊆ D)
    (len : fuel ≤ 2^64)
    (loc : ∀ h, eligible (hide s h) → LocalStep s fuel slots (driver J m s fuel) h)
    (bridge : ∀ h : Hash, bad (evalWithAnswerFn h p) →
      eligible (hide s h) ∧ gaveUp J m s fuel slots h = true) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal
      (𝔼 x : Env D fuel, initial s eligible x * failed (attempt J m s D fuel) fuel slots [] x) := by
  rw [← probEvent_evalSPMF (withRandomOracle p), withRandomOracle_eager p D covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  apply ENNReal.ofReal_le_ofReal
  let score (h : Hash) (tape : Fin fuel → BitVec 256) : ℝ :=
    (if eligible h then 1 else 0) *
      (if gaveUp J m s fuel slots (restore s h tape) then 1 else 0)
  refine le_trans ?_ ((tape_expect sub len score).trans ?_).le
  · refine Finset.expect_le_expect fun g _ => ?_
    let h := extend D ∅ g
    change (if bad (evalWithAnswerFn h p) then (1:ℝ) else 0) ≤
      score (hide s h) (fun i => h (index s h i.val))
    unfold score
    by_cases e : bad (evalWithAnswerFn h p)
    · obtain ⟨ok, gave⟩ := bridge h e
      have fail := (replay J m s (seen len s h) (loc h ok)).mpr gave
      rw [if_pos e, if_pos ok, if_pos fail, one_mul]
    · rw [if_neg e]
      split_ifs <;> norm_num
  · rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [failed_eq, score, initial, table]
    rfl

variable {a : Access (History Pl) (Env D fuel)} {u v : ℚ}

/-- The event bound retains the initial eligible mass. No retry rate
is assumed at an individual outside hash. -/
theorem event_le (sub : pool s ⊆ D)
    (covers : footprint (liftM p : OracleComp World α) ⊆ D)
    (len : fuel ≤ 2^64)
    (loc : ∀ h, eligible (hide s h) → LocalStep s fuel slots (driver J m s fuel) h)
    (bridge : ∀ h : Hash, bad (evalWithAnswerFn h p) →
      eligible (hide s h) ∧ gaveUp J m s fuel slots h = true)
    (safe : a.Moves (attempt J m s D fuel) fuel slots)
    (rates : a.Rates (attempt J m s D fuel) fuel slots u v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ok : a.Prefix fuel slots [] (initial s eligible)) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal
      ((𝔼 x : Env D fuel, initial s eligible x) * (RetryH.H u v fuel slots : ℝ)) :=
  (event_le_failed J m s p bad eligible sub covers len loc bridge).trans
    (ENNReal.ofReal_le_ofReal (Access.limitBy safe rates hu hv le_rfl le_rfl ok))

/-- The seeded honest loop itself, at general fuel and slot counts. -/
def seeded (fuel slots : ℕ) :=
  hQuery (seed s) >>= fun y => Loop.loop J m (start y) fuel slots fuel 0 []

theorem gives_up_le (sub : pool s ⊆ D)
    (covers : footprint (liftM (seeded J m s fuel slots) : OracleComp World (Option Out)) ⊆ D)
    (len : fuel ≤ 2^64) (loc : ∀ h, LocalStep s fuel slots (driver J m s fuel) h)
    (safe : a.Moves (attempt J m s D fuel) fuel slots)
    (rates : a.Rates (attempt J m s D fuel) fuel slots u v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ready : ∀ x, a.ready fuel slots [] x) :
    Pr[fun o : Option Out => o.isNone = true | withRandomOracle (seeded J m s fuel slots)] ≤
      ENNReal.ofReal (RetryH.H u v fuel slots : ℝ) := by
  have ok : a.Prefix fuel slots [] (initial s (fun _ => True)) := by
    unfold initial
    simp only [if_true]
    exact ⟨fun _ => zero_le_one, fun x _ => ⟨ready x, fun _ _ => rfl⟩⟩
  refine (event_le J m s _ (fun o => o.isNone = true) (fun _ => True)
    sub covers len (fun h _ => loc h) ?_ safe rates hu hv ok).trans_eq ?_
  · intro h hb
    rw [seeded, evalWithAnswerFn_bind] at hb
    exact ⟨trivial, hb⟩
  · simp only [initial, if_true, Fintype.expect_const, one_mul]

/-- At the target counts, with rates supplied on legal prefixes. -/
theorem gives_up_tail {a : Access (History Pl) (Env D (2^25))}
    (sub : pool s ⊆ D)
    (covers : footprint (liftM (seeded J m s (2^25) 26) : OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (driver J m s (2^25)) h)
    (safe : a.Moves (attempt J m s D (2^25)) (2^25) 26)
    (rates : a.Rates (attempt J m s D (2^25)) (2^25) 26 u v)
    (hu : 0 ≤ u) (hs : u ≤ 1 - 1/120000) (hv : 0 ≤ v) (hr : v ≤ 1/10^10)
    (ready : ∀ x, a.ready (2^25) 26 [] x) :
    Pr[fun o : Option Out => o.isNone = true | withRandomOracle (seeded J m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  (gives_up_le J m s sub covers (by decide) loc safe rates hu hv ready).trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (RetryH.tail u v hu hs hv hr)))

#print axioms event_le_failed
#print axioms event_le
#print axioms gives_up_le
#print axioms gives_up_tail
end
end Uniform2752.RetryPrefix
