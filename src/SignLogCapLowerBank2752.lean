import SignLogOtherChains2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (untouched)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {q d : Word} {xs : List Word}
    {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}
    {live next : Word → Prop}

theorem Chain.transport (a : Chain s q xs d) (first : pointer t q = pointer s q)
    (links : ∀ p ∈ xs, pointer t (p+28) = pointer s (p+28)) :
    Chain t q xs d := by
  induction a with
  | nil valid zero => exact .nil valid (first.trans zero)
  | cons valid read node _ ih =>
    exact .cons valid (first.trans read) node
      (ih (links _ (List.mem_cons_self ..))
        (fun x hx => links x (List.mem_cons_of_mem _ hx)))

structure Bank (s : MachineState) (head : Fin 128 → Word) (live : Word → Prop)
    (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  chain : ∀ i, Chain s (head i) (ps i) (ends i)
  distinct : Function.Injective ends
  used : ∀ i p, p ∈ ps i → live p

theorem Bank.clear (slots : ∀ i, accessValid (head i) 4 = true)
    (zero : ∀ i, pointer s (head i) = 0) (distinct : Function.Injective head) :
    Bank s head live (fun _ => []) head :=
  ⟨fun i => .nil (slots i) (zero i), distinct, by simp⟩

theorem Bank.frame (a : Bank s head live ps ends)
    (first : ∀ i, pointer t (head i) = pointer s (head i))
    (links : ∀ p, live p → pointer t (p+28) = pointer s (p+28)) :
    Bank t head live ps ends :=
  ⟨fun i => (a.chain i).transport (first i) (fun p hp => links p (a.used i p hp)),
    a.distinct, a.used⟩

theorem Bank.insert {k : Fin 128} (a : Bank s head live ps ends)
    (out : Outcome s t (ends k) (ps k) 256) (ok : Accept s (ps k) 256)
    (fresh : Pending s (ends k) (s.getReg .x8))
    (space : ∀ i, ends i ≠ s.getReg .x8 + 28)
    (old : ∀ p, live p → next p) (new : next (s.getReg .x8)) :
    Bank t head next (fun i => if i = k then ps k ++ [s.getReg .x8] else ps i)
      (fun i => if i = k then s.getReg .x8 + 28 else ends i) := by
  constructor
  · intro i
    by_cases h : i = k
    · rw [if_pos h,if_pos h,h]
      exact out.extended (a.chain k) fresh ok
    rw [if_neg h,if_neg h]
    obtain ⟨v,z⟩ := (a.chain k).terminal
    exact (untouched (a.chain i) v z (fun e => h (a.distinct e.symm))
      ((s.getReg .x8).truncate 32)).keep (out.saved ok).2
  · intro i j eq
    dsimp only at eq
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact hi.trans hj.symm
    · rw [if_pos hi,if_neg hj] at eq
      exact (space j eq.symm).elim
    · rw [if_neg hi,if_pos hj] at eq
      exact (space i eq).elim
    · rw [if_neg hi,if_neg hj] at eq
      exact a.distinct eq
  · intro i p hp
    by_cases h : i = k
    · rw [if_pos h,List.mem_append,List.mem_singleton] at hp
      rcases hp with prior|rfl
      · exact old p (a.used k p prior)
      · exact new
    rw [if_neg h] at hp
    exact old p (a.used i p hp)

#print axioms Chain.transport
#print axioms Bank.clear
#print axioms Bank.frame
#print axioms Bank.insert
theorem Chain.end_cases (a : Chain s q xs d) :
    d = q ∨ ∃ p ∈ xs, d = p+28 := by
  induction a with
  | nil => exact Or.inl rfl
  | @cons a p d ys _ _ _ _ ih =>
    right
    rcases ih with h|⟨x,hx,e⟩
    · exact ⟨p,List.mem_cons_self ..,h⟩
    · exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem Bank.space {p : Word} (a : Bank s head live ps ends)
    (apart : ∀ i, head i ≠ p+28) (unused : ¬live p) (i : Fin 128) :
    ends i ≠ p+28 := by
  rcases (a.chain i).end_cases with e|⟨x,hx,e⟩
  · exact e.symm ▸ apart i
  intro eq
  have same : x = p := add_right_cancel (e.symm.trans eq)
  exact unused (same ▸ a.used i x hx)

#print axioms Bank.space
end Alias29.U2752.LogHeads.Append
