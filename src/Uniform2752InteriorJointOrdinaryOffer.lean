import Uniform2752InteriorJointFirstDispatch

/-! JointOrdinaryOffer2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}
def Scheduled (j b d : Nat) : Prop :=
  let t := codeDay j d
  j/4 < b ∧ b ≤ t/4 ∧ j < t ∧ t ≤ j+6 ∧ (d = t-j ∨ d = t-j+6)

theorem descFuture (x : Desc k q) (b : Nat) (h : (change x b).val ≠ 0) :
    Scheduled x.date.val b (change x b).val := by
  unfold change at h ⊢
  dsimp only at h ⊢
  split
  · rename_i hb
    rw [if_pos hb] at h
    cases hc : x.compulsoryArr with
    | none =>
      rw [hc] at h
      by_cases e : 1 ≤ x.nearCase.val ∧ x.nearCase.val ≤ 6 ∧ b ≤ (x.date.val+x.nearCase.val)/4
      · simp only [e, and_self, true_and, dite_true, Scheduled, codeDay, if_true]
        omega
      · simp [e] at h
    | some p =>
      obtain ⟨t,i⟩ := p
      rw [hc] at h
      by_cases e : b ≤ t.val/4 ∧ x.date.val < t.val ∧ t.val ≤ x.date.val+6
      · have no : ¬ 6+(t.val-x.date.val) ≤ 6 := by omega
        simp only [e, and_self, dite_true, Scheduled, codeDay, if_neg no]
        omega
      · simp [e] at h
  · rename_i hb
    simp [hb] at h
#print axioms descFuture

theorem edgeScheduled (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) (nz : (addr b s).change ≠ 0) :
    Scheduled c.2.2 b (addr b s).change := by
  obtain ⟨y,hy,he,_⟩ := edgeCodes S c b s x live
  rw [he] at nz ⊢
  rw [hy]
  exact descFuture y b nz

def InWindow (j d : ℕ) (c : Case) (a : Dated.Data) : Prop :=
  let t := codeDay j d
  t ≤ j + (if c.1 then 2 else 6) ∧
    (6 < d → ∀ f ∈ a.flags (t/4), f.forced (t%4) ≠ none)

theorem ordinaryDispatch (S : Source k q) (c : Case) (l : Ledger)
    (phys : PhysicalRow) (g : Program State) (b : ℕ) (s x : State)
    (ord : b ≠ c.2.2/4) (hj : c.2.2+6 < 44)
    (live : EdgeLive (supported S.family c) b s x)
    (window : (addr b s).change ≠ 0 →
      InWindow c.2.2 (addr b s).change c (l.data q c))
    (v : State → ℚ) (cost : RowCost S c phys b s (addr b s).change v)
    (bound : ∀ y, g.w b s y ≤ scale b s.2.2.1.val * v y) :
    Dispatch S c l.base l.menu phys g b s := by
  right
  intro fi hf _
  rw [if_neg ord]
  refine ⟨?_,v,cost,bound⟩
  by_cases z : (addr b s).change = 0
  · exact (Dated.offers _ _ _ _).mpr (Or.inl z)
  obtain ⟨late,before,low,hi,key⟩ := edgeScheduled S c b s x live z
  obtain ⟨upper,op⟩ := window z
  refine Dated.dayOffer k q c (l.data q c) b (codeDay c.2.2 (addr b s).change)
    (addr b s).change ⟨Nat.le_of_lt late,before⟩ (by omega)
    (fun i _ => ledgerActive l q c i) low upper ?_ fi hf
  rcases key with plain|forced
  · exact Or.inl plain
  · exact Or.inr ⟨forced,op (by omega)⟩

#print axioms edgeScheduled
#print axioms ordinaryDispatch
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
