import Uniform2754CallsSplit

/-! The additional independent coordinates are exactly the seven intermediate
labels at each half and quarter. Finished endpoints already occur on Tape.
The scan can stop at any prefix of each list. -/
namespace Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000

abbrev Band (sites entries : ℕ) := (Fin sites × Fin 7) × Fin entries

def collisions {N V : Type} {sites entries : ℕ} (π : V → N)
    (h : Band sites entries → V) : Prop :=
  ∃ a : Fin sites × Fin 7, ¬ (List.ofFn fun i => π (h (a,i))).Nodup

def comparisons (sites entries : ℕ) := sites * 7 * (entries * (entries-1) / 2)

variable {N V : Type} [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → N) (atom : ∀ y, (#{v | π v = y} : ℝ) ≤ (1/2^126) * Fintype.card V)

include atom in
theorem band_loss (s m : ℕ) :
    pr (fun h : Band s m → V => collisions π h) ≤ (comparisons s m : ℝ) / 2^126 := by
  let bump (a : Fin s × Fin 7) (h : Band s m → V) :=
    ¬ (List.ofFn fun i => π (h (a,i))).Nodup
  have bd (a : Fin s × Fin 7) : pr (bump a) ≤
      ((m * (m-1) / 2 : ℕ) : ℝ) * (1/2^126) :=
    repeat_prob π _ (by positivity) atom (I := Band s m) (m := m)
      ⟨fun i => (a,i),fun _ _ h => congrArg Prod.snd h⟩
  refine (pr_mono (Q := fun h => ∃ a ∈ univ, bump a h)
    (fun _ ⟨a,h⟩ => ⟨a,mem_univ _,h⟩)).trans ?_
  refine (pr_exists univ bump _ (fun a _ => bd a)).trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,comparisons]
  push_cast
  exact le_of_eq (by ring)

def halves : Width → ℕ
  | .w16 => 25 | .w32 => 17 | .w64 => 15

abbrev Half (w : Width) := Band (2*w.owners) (halves w)
abbrev Quarter (w : Width) := Band (4*w.owners) 5

theorem degree_count (w : Width) :
    comparisons (2*w.owners) (halves w) + comparisons (4*w.owners) 5 =
      inner (Shortage.profile w.owners) := by cases w <;> decide +kernel

abbrev Expanded (N V : Type) (w : Width) :=
  Tape N V w × ((Half w → V) × (Quarter w → V))

variable [Fintype N] (res : ∀ b, N → Fin (2^b))
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v)) {w : Width}

def flawed (p : Expanded N V w) : Prop :=
  ¬ Goodn π res (shape w) p.1.1 ∨ collisions π p.2.1 ∨ collisions π p.2.2

include atom bal in
theorem expanded_loss (w : Width) :
    pr (fun p : Expanded N V w => flawed π res p) ≤ Shortage.bill w.owners := by
  unfold flawed
  refine (pr_or _ _).trans (le_trans ?_ (independent π res bal w atom))
  apply add_le_add
  · rw [pr_fst (Ω := Tape N V w) (fun t => ¬ Goodn π res (shape w) t.1),
      pr_fst (fun t => ¬ Goodn π res (shape w) t)]
  · rw [pr_snd (Ω' := (Half w → V) × (Quarter w → V))
      (fun t => collisions π t.1 ∨ collisions π t.2)]
    refine (pr_or _ _).trans ?_
    rw [pr_fst (fun t : Half w → V => collisions π t),
      pr_snd (fun t : Quarter w → V => collisions π t),
      internalBudget,←degree_count,Nat.cast_add,add_div]
    exact add_le_add (band_loss π atom _ _) (band_loss π atom _ _)

include atom bal in
theorem work_moment (acc : V → Bool)
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
       ((2^24 / 131 * 3175861515109864899717998550155069 : ℕ) : ℝ) / Alias29.SearchCost.Tt)
    (visit : Expanded N V w → Visit w)
    (costed : ∀ p, ¬ flawed π res p → (visit p).work ≤ needed π res acc p.1) :
    (𝔼 a, R ^ (visit a).work) ≤ (Signing.Sr 0 : ℝ) * R ^ feeAt w := by
  refine transfer π res acc bal hx visit Prod.fst (fun p => decide (flawed π res p))
    (fun g => ex_fst g) ?_ ?_
  · intro p h
    have nf : ¬ flawed π res p := of_decide_eq_false h
    exact ⟨by by_contra bad; exact nf (.inl bad),costed p nf⟩
  · simpa only [prob,pr,decide_eq_true_eq] using expanded_loss π atom res bal w

#print axioms expanded_loss
#print axioms work_moment
end
end Uniform2754.Calls
