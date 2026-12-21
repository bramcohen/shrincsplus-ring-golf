import Uniform2754OrderedPinPaths
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

def mass (hit : Prop) [Decidable hit] : ℚ :=
  if hit then 15 * laps * 256 else 15 * 2^44

def state (hit : Prop) [Decidable hit] : Status :=
  if hit then .centered else .pending

@[irreducible] def slice (w : Path) (hit : Prop) : Finset Sample :=
  univ.filter fun x => x.1.1 = w.site 36 ↔ hit

theorem history (w : Path) (hw : (w.site 0).val < 16)
    (hit : Prop) [Decidable hit] :
    let a : Fin 16 := ⟨(w.site 0).val,hw⟩
    Paired.History (path a) (owner a) w (slice w hit) 9 (mass hit) (state hit) := by
  intro a
  have spec : ∀ x ∈ slice w hit, x.1.1 = w.site 36 ↔ hit :=
    by
      intro x hx
      unfold slice at hx
      simp only [mem_filter] at hx
      exact hx.2
  constructor
  · intro x hx
    change (path a x).site 36 = w.site 36 ↔ _
    rw [pinned,spec x hx]
    by_cases h : hit <;> simp [state,h,Status.live]
  by_cases h : hit
  · rw [state,if_pos h]
    intro T sub eq
    have c : T.card ≤ (univ : Finset Copy).card := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
      intro x hx y hy e
      have z := (spec x (sub hx)).mpr h
      have t := (spec y (sub hy)).mpr h
      refine Prod.ext (Prod.ext (z.trans t.symm) ?_) e
      rw [← tail a x,← tail a y]
      funext i
      exact (eq x hx y hy).2 (36+i.val) (by omega) (by omega)
    simp only [card_univ,Copy,Fintype.card_prod,Fintype.card_fin] at c
    rw [mass,if_pos h]
    norm_num [laps] at c ⊢
    have t : (T.card : ℚ) ≤ 503070825 := by exact_mod_cast c
    linarith only [t]
  rw [state,if_neg h]
  constructor
  · intro T sub eq
    have c : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨r,d⟩ := eq x hx y hy
      exact uniqueCore a ((canonical 0).2 _ _ r (fun i hi => d i (Nat.zero_le _) hi))
    rw [mass,if_neg h]
    norm_num
    linarith
  intro x _
  refine ⟨fun e => ?_,rfl⟩
  have r : owner a x = a := Fin.ext (congrArg (fun z : Site => z.val) e)
  exact Fin.succAbove_ne a x.2.1 r

#print axioms history
