import Uniform2752InteriorHistoryAssembly

/-! Conditional interface for the selected grid. Only traces with a
supported description require a physical history decomposition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000


open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Bands.Boundary
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {f : Kernel}

def supported (F : Family k q) (c : Case) (u : Program.Trace State 11) : Prop :=
  ∃ x ∈ members F c u, ∃ a r, F.mass x a r ≠ 0

theorem inactive {u : Program.Trace State 11} (dead : ¬ supported F c u)
    (g : Program State) (nn : ∀ b s x, b < 11 → 0 ≤ g.w b s x) :
    Nonempty (Slices F c g u (fun _ => Unit) Empty) := by
  refine ⟨⟨fun _ _ _ _ => (),fun _ _ => 0,fun _ _ => le_rfl,?_,
    fun _ => ∅,fun _ _ _ _ => 0,fun _ _ => 0,?_,?_,?_⟩⟩
  · intro i
    rw [sum_const_zero]
    exact nn _ _ _ i.isLt
  · intro z a r
    rw [sum_empty]
    refine le_of_eq (sum_eq_zero fun x hx => ?_)
    exact Classical.byContradiction fun ne => dead ⟨x,(mem_filter.mp hx).1,a,r,ne⟩
  · intro z x
    exact Empty.elim x
  · intro z
    rw [sum_empty,prod_eq_zero (mem_univ (0 : Fin 11)) (by rfl),mul_zero]

structure Certificate (F : Family k q) (c : Case) (f : Kernel) where
  p : Inputs
  G : ℕ → ℕ → ℚ
  w : ℕ → State → State → ℚ
  phys : PhysicalRow
  H : ℕ → ℕ → ℕ → ℚ
  firstDate : Fin 11
  atDate : firstDate.val = c.2.2 / 4
  ends : Ends (16*2^k.val) q p G
  pos : ∀ a b, 0 ≤ G a b
  fit : EntryFit p.den p.blocks phys
  mix : MixFit p.front p.blocks H
  nn : ∀ b s x, b < 11 → 0 ≤ w b s x
  slices : ∀ u : Program.Trace State 11, supported F c u →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)) (X : Type),
      Nonempty (Slices F c (program (16*2^k.val) q G w) u B X)
  first : ∀ s, PhysicalDate phys H p
    (scaled (program (16*2^k.val) q G w) firstDate handoff) addr firstDate.val s
  other : ∀ b, b < 11 → b ≠ firstDate.val → ∀ s,
    PhysicalDate phys H p (program (16*2^k.val) q G w) addr b s
  recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial
  eval : p.roundedValue = some (f k q c (previous k q c))

theorem Certificate.bound (h : Certificate F c f) (hq : q ≤ 28) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  refine schedule_bound h.firstDate _ h.ends hq h.pos h.fit h.mix h.nn
    (blocks_of_slices ?_) h.first h.other h.recur h.eval
  intro u
  by_cases live : supported F c u
  · exact h.slices u live
  · exact ⟨fun _ => Unit,inferInstance,Empty,inactive live _ h.nn⟩

theorem joint_of_certificates (families : ∀ k q, Family k q)
    (pays : ∀ k q, (families k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (families k (i.val+1)).E a r)
    (cert : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      Nonempty (Certificate (families k q) c f))
    {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine joint_bound families pays event ?_ wt total
  intro k q lo hi c hc
  obtain ⟨h⟩ := cert k q lo hi c hc
  exact h.bound hi

#print axioms inactive
#print axioms Certificate.bound
#print axioms joint_of_certificates
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
