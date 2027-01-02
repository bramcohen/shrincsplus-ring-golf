import SignLogCapNondraw2752

/-! Fixed lists of upper-row shortage sites. See SignLogUpperModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def lim (n d : ℕ) := if n ≤ d then 2 ^ (d - n) else 0

def Cover (k : Fin 3) (T n : ℕ) (E : (Fin T → Ans) → Prop) : Prop :=
  ∃ F : (d : Fin 8) → List (Fixed k d T),
    (∀ d, (F d).length ≤ lim n d.val) ∧
    ∀ ω, E ω → ∃ d, ∃ x ∈ F d, x.short (fun t => lowBits 120 (ω t))

variable {T n : ℕ} {k : Fin 3} {d : Fin 8} {E L R : (Fin T → Ans) → Prop}

theorem Cover.empty (h : ∀ ω, ¬ E ω) : Cover k T n E :=
  ⟨fun _ => [], fun _ => Nat.zero_le _, fun ω hE => False.elim (h ω hE)⟩

def singletonAt (x : Fixed k d T) (j : Fin 8) : List (Fixed k j T) :=
  if h : d = j then [h ▸ x] else []

theorem budget (x : Fixed k d T) (j : Fin 8) :
    (singletonAt x j).length + (lim (d.val + 1) j.val + lim (d.val + 1) j.val) ≤
      lim d.val j.val := by
  by_cases eq : d = j
  · subst j
    simp [singletonAt, lim, show ¬ d.val + 1 ≤ d.val by omega]
  rw [singletonAt, dif_neg eq, List.length_nil, Nat.zero_add]
  by_cases lt : j.val < d.val
  · simp [lim, Nat.not_le.mpr lt, show ¬d.val + 1 ≤ j.val by omega]
  have h : d.val + 1 ≤ j.val := by omega
  rw [lim, lim, if_pos h, if_pos (by omega : d.val ≤ j.val)]
  rw [show j.val - d.val = j.val - (d.val + 1) + 1 by omega, Nat.pow_succ, Nat.mul_two] <;> exact Nat.le_refl _

theorem Cover.node (x : Fixed k d T)
    (l : Cover k T (d.val + 1) L) (r : Cover k T (d.val + 1) R)
    (h : ∀ ω, E ω → x.short (fun t => lowBits 120 (ω t)) ∨ L ω ∨ R ω) :
    Cover k T d.val E := by
  obtain ⟨F, hf, lf⟩ := l
  obtain ⟨G, hg, rg⟩ := r
  refine ⟨fun j => singletonAt x j ++ (F j ++ G j), fun j => ?_, ?_⟩
  · rw [List.length_append, List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (hf j) (hg j)) _) (budget x j)
  intro ω hE
  rcases h ω hE with hx|hl|hr
  · exact ⟨d, x, List.mem_append.mpr (.inl (by simp [singletonAt])), hx⟩
  · obtain ⟨j, y, hy, hs⟩ := lf ω hl
    exact ⟨j, y, List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hy))), hs⟩
  · obtain ⟨j, y, hy, hs⟩ := rg ω hr
    exact ⟨j, y, List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hy))), hs⟩

theorem Cover.upper (h : Cover k T 0 E) : Upper k E := by
  obtain ⟨F, hf, cov⟩ := h
  let sites := Finset.univ.filter fun j : Site => j.2.val < (F j.1).length
  let x : (j : sites) → Fixed k j.val.1 T := fun j =>
    (F j.val.1)[j.val.2.val]'(Finset.mem_filter.mp j.property).2
  apply slot_upper k sites x
  intro ω hE
  obtain ⟨d, y, hy, hs⟩ := cov ω hE
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hpow : i < 2 ^ d.val := lt_of_lt_of_le hi (by simpa [lim] using hf d)
  exact ⟨⟨⟨d, i, hpow⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hs⟩

def Tracked {Q V : Type} (k : Fin 3) (n : ℕ) (M : TreeModel Q V) : Prop :=
  ∀ {T : ℕ} (e : Fin M.T ↪ Fin T), Cover k T n (fun ω => M.oldShort (ω ∘ e))

#print axioms Cover.empty
#print axioms budget
#print axioms Cover.node
#print axioms Cover.upper
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
