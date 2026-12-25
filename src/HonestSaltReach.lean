import HonestRetryReach
import HonestSaltHistory

/-! Section 3.2. Starting with the message family hidden, only the
prefix of the salt stream can change. A loop recording one failure per
retry needs rate checks on histories shorter than its slot budget. -/

namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 Alias29.SignRetry
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {s : MachineState} {h seen : Hash} {fuel slots n k i : ℕ}

/-- After i visits, the table can differ from the hidden environment
only at the first i window addresses. -/
def Prefix (s : MachineState) (h seen : Hash) (i : ℕ) : Prop :=
  ∀ q, (∀ j < i, q ≠ index s h j) → seen q = hide s h q

attribute [local irreducible] seed message stream index hide

theorem Prefix.outside (p : Prefix s h seen i) (q : Query)
    (hq : q ∉ Set.range (message s)) : seen q = h q := by
  refine (p q ?_).trans ((hidden s h).outside q hq)
  intro j _ e
  apply hq
  rw [e, index, stream_eq]
  exact ⟨_,rfl⟩

theorem Prefix.next (p : Prefix s h seen i) (a : BitVec 256) :
    Prefix s h (reveal s seen i a) (i+1) := by
  have se : seen (seed s) = h (seed s) := p.outside _ fun ⟨r,e⟩ => seed_ne s r e
  have addr : index s seen i = index s h i := by rw [index, index, se]
  intro q hq
  rw [reveal_other a (fun e => hq i (by omega) (e.trans addr))]
  exact p q fun j hj => hq j (by omega)

/-- Even when the salt wraps, the current address still has its
initial zero value before the fresh draw. -/
theorem Prefix.current (p : Prefix s h seen i) (len : fuel ≤ 2^64) (hi : i < fuel) :
    seen (index s h i) = 0 := by
  have fresh : ∀ j < i, index s h i ≠ index s h j := by
    intro j hj e
    rw [index, index] at e
    have eq : (⟨i,hi⟩ : Fin fuel) = ⟨j,hj.trans hi⟩ := by
      apply stream_injective len s (h (seed s))
      exact e
    exact hj.ne (congrArg Fin.val eq.symm)
  rw [p _ fresh, hide, if_pos]
  rw [index, stream_eq]
  exact ⟨_,rfl⟩

variable {S : Type} {step : Hash → Visit S Unit} {initial : S} {z : Hash × S}

theorem sampled_prefix
    (r : Reached (sampled s fuel step) fuel slots (hide s h,initial) n k z) :
    Prefix s h z.1 (fuel - n) := by
  induction r with
  | start => exact fun q _ => Eq.refl (hide s h q)
  | @skip n k y z prev x e ih =>
    simp only [sampled] at e
    have lt := prev.limits.1
    rw [show fuel - n = fuel - (n+1) + 1 by omega]
    split at e <;> cases e
    exact ih.next x
  | @retry n k y z prev x e ih =>
    simp only [sampled] at e
    have lt := prev.limits.1
    rw [show fuel - n = fuel - (n+1) + 1 by omega]
    split at e <;> cases e
    exact ih.next x

variable {P : Type} {visit : Hash → Visit (List P) Unit}

/-- The only structural check on the fixed-hash history. -/
def Records (visit : Hash → Visit (List P) Unit) : Prop :=
  ∀ g n k fs, match visit g n k fs () with
    | .issue => True
    | .skip t => t.length = fs.length
    | .retry t => t.length = fs.length + 1

theorem Records.length (updates : Records visit) {fs : List P}
    (r : Reached (sampled s fuel visit) fuel slots (hide s h,[]) n k (seen,fs)) :
    fs.length + k = slots := by
  refine r.spent (fun z => z.2.length) rfl ?_
  rintro i j ⟨g,xs⟩ x
  have eq := updates (reveal s g (fuel - (i+1)) x) i j xs
  simp only [sampled]
  cases v : visit (reveal s g (fuel - (i+1)) x) i j xs () <;> rw [v] at eq <;> exact eq

/-- Rates may depend on the exact table and history. No test is
required after the last slot or outside the available prefix. -/
theorem history_bound (updates : Records visit) (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots)
    (rates : ∀ n < fuel, ∀ k < slots, ∀ seen fs,
      Prefix s h seen (fuel - (n+1)) → fs.length + (k+1) = slots →
      fs.length ≤ fuel - (n+1) →
      (𝔼 x, skipped (sampled s fuel visit n k (seen,fs) x)) ≤ 1 - 1/120000 ∧
      (𝔼 x, retried (sampled s fuel visit n k (seen,fs) x)) ≤ 1/10^10) :
    SignRetry.failure (sampled s fuel visit) fuel slots (hide s h,[]) ≤ 1/2^395 := by
  have both (n k : ℕ) (z : Hash × List P)
      (r : Reached (sampled s fuel visit) fuel slots (hide s h,[]) (n+1) (k+1) z) :=
    rates n r.limits.1 k r.limits.2.1 z.1 z.2 (sampled_prefix r) (updates.length r)
      (by
        have count := updates.length r
        have bound := r.limits.2.2
        omega)
  exact Reached.absolute (fun n k z r => (both n k z r).1)
    (fun n k z r => (both n k z r).2) hn hk

#print axioms Prefix.current
#print axioms sampled_prefix
#print axioms Records.length
#print axioms history_bound
end
end Alias29.Contest.SaltWire
