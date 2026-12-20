import Uniform2754LatePrefixSeen
import Mathlib.Tactic.Tauto

/-!
A trace leaves out single choices serving from already observed lanes.
If a single uses a pending pair member its observation is also redundant,
since the pair is recorded at the same observation date.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open scoped Classical
noncomputable section

abbrev Action (n : ℕ) := (Fin n × Bool) ⊕ (Bool → Fin n)
abbrev Trace (n j : ℕ) := Fin j → Option (Action n)
variable {n j : ℕ}
variable (a : Fin j → Action n) (C L : Fin n → ℕ → Prop)

def pending (b : Trace n j) (i : Fin n) (u : ℕ) :=
  ∃ (t : Fin j) (p : Bool → Fin n) (z : Bool), t.val+1 = u ∧ b t = some (.inr p) ∧ p z = i

def singleAt (b : Trace n j) (i : Fin n) (u : ℕ) :=
  ∃ (t : Fin j) (z : Bool), t.val = u ∧ b t = some (.inl (i,z))

def logAt (b : Trace n j) (i : Fin n) : ℕ → Prop
  | 0 => False
  | u+1 => singleAt b i u ∨ pending b i u

def erase : Trace n j := fun t =>
  match a t with
  | .inr p => some (.inr p)
  | .inl (i,z) =>
    if live (C i) (L i) t.val ∨ pending (some ∘ a) i t.val then none
    else some (.inl (i,z))

theorem erase_pair (t : Fin j) (p : Bool → Fin n) :
    erase a C L t = some (.inr p) ↔ a t = .inr p := by
  unfold erase
  cases a t with
  | inl q => cases q; simp only; split <;> simp
  | inr q => simp

theorem erase_single (t : Fin j) (i : Fin n) (z : Bool) :
    erase a C L t = some (.inl (i,z)) ↔
      a t = .inl (i,z) ∧ ¬live (C i) (L i) t.val ∧ ¬pending (some ∘ a) i t.val := by
  unfold erase
  cases a t with
  | inl q =>
    obtain ⟨u,v⟩ := q
    by_cases e : u = i
    · subst u
      simp only; split <;> simp_all; tauto
    · simp only; split <;> simp [e]
  | inr q => simp

theorem pending_erase (i : Fin n) (u : ℕ) :
    pending (erase a C L) i u ↔ pending (some ∘ a) i u := by
  simp only [pending, erase_pair, Function.comp_apply, Option.some.injEq]

theorem erase_seen (logs : ∀ i u, L i (u+1) ↔ logAt (some ∘ a) i (u+1))
    (i : Fin n) (t : ℕ) :
    seen (C i) (L i) t ↔ seen (C i) (logAt (erase a C L) i) t := by
  apply seen_congr
  intro u off
  rw [logs, logAt, logAt, pending_erase]
  by_cases h : pending (some ∘ a) i u
  · simp [h]
  rw [or_iff_left h, or_iff_left h]
  constructor
  · rintro ⟨s,z,rfl,hz⟩
    exact ⟨s,z,rfl,(erase_single a C L s i z).mpr ⟨Option.some.inj hz,off,h⟩⟩
  · rintro ⟨s,z,rfl,hz⟩
    exact ⟨s,z,rfl,congrArg some ((erase_single a C L s i z).mp hz).1⟩


def finalDate (observed : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | u+1 => if observed (u+1) then u+1 else finalDate observed u

theorem finalDate_eq {observed : ℕ → Prop} {r t : ℕ}
    (le : r ≤ t) (hr : observed r) (last : ∀ u ≤ t, observed u → u ≤ r) :
    finalDate observed t = r := by
  induction t with
  | zero => rw [finalDate]; omega
  | succ u ih =>
    rw [finalDate]
    split
    · rename_i h
      exact le_antisymm (last _ le_rfl h) le
    · rename_i h
      have ne : r ≠ u + 1 := fun e => h (e ▸ hr)
      exact ih (by omega) fun v hv h => last v (by omega) h

theorem erased_stop (logs : ∀ i u, L i (u+1) ↔ logAt (some ∘ a) i (u+1))
    (i : Fin n) {first r : ℕ} (start : first = 0 ∨ L i first)
    (bound : ∀ u, L i u → u ≤ first) (lo : first ≤ r) (hi : r ≤ j+1)
    (run : ∀ u, first ≤ u → u < r → C i u) (finish : r < j+1 → ¬ C i r) :
    finalDate (seen (C i) (logAt (erase a C L) i)) (j+1) = r := by
  apply finalDate_eq hi
  · exact (erase_seen a C L logs i r).mp (seen_of_run start lo run)
  · intro u hu obs
    exact last_seen finish (fun t h => Nat.le_trans (bound t h) lo) hu
      ((erase_seen a C L logs i u).mpr obs)

#print axioms erase_seen
#print axioms erased_stop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
