import Uniform2752InteriorJointEndpointOffer
import Uniform2752InteriorJointLedger

/-! JointFirstDispatch2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Uniform2752InteriorBandSieveUpperRef
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
variable {k : Fin 3} {q : ℕ}

theorem ledgerActive (l : Ledger) (q : ℕ) (c : Case) (i : ℕ) :
    ∃ x, x ∈ (l.data q c).flags i := by
  have z : 0 ∈ labels i := by
    unfold labels
    split
    · exact List.mem_range.mpr (by positivity)
    · simp
  rw [← l.shape i] at z
  obtain ⟨x,hx,_⟩ := List.mem_map.mp z
  unfold Ledger.data Dated.fill
  exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

structure FirstWitness (S : Source k q) (c : Case) (l : Ledger) (phys : PhysicalRow)
    (g : Program State) (b : ℕ) (s : State) (fi : FlagIn) where
  v0 : ℕ
  xs : List ℕ
  H0 : ℚ
  H : ℕ → ℚ
  v : ℕ → State → ℚ
  row : let menu := l.menu fi.f
        upperRef q (menu.front.rate s.2.2.1.val menu.cap) menu.first menu.triple menu.K = v0::xs
  noEnd : H0 ≤ v0
  ages : ∀ i < 6, H i ≤ (xs.getD i 0 : ℕ)
  active : ∀ i < 6, H i ≠ 0 → i+1 ≤ (if c.1 then 2 else 6) ∧
    c.2.2+i+1 < 44 ∧ ∀ x ∈ (l.data q c).flags ((c.2.2+i+1)/4), x.forced ((c.2.2+i+1)%4) ≠ none
  pos : ∀ d y, 0 ≤ v d y
  rows : ∀ d ∈ (alternatives (Dated.inputs k q c (l.data q c)) b fi).map Prod.fst,
    RowCost S c phys b s d (v d) ∧
    ∀ y, v d y ≠ 0 → (addr (b+1) y).change = nextCode c.2.2 b d
  physical : ∀ y, g.w b s y ≤ scale b s.2.2.1.val *
    ∑ d ∈ Finset.range 13, v d y * (Dated.ageNum xs H0 H d / 2^231)

theorem firstDispatch (S : Source k q) (c : Case) (l : Ledger) (phys : PhysicalRow)
    (g : Program State) (b : ℕ) (s : State) (hb : b = c.2.2/4)
    (witness : ∀ fi ∈ (Dated.matrixBlock c (l.data q c) b).flags,
      (addr b s).flag = fi.f → Nonempty (FirstWitness S c l phys g b s fi)) :
    Dispatch S c l.base l.menu phys g b s := by
  right
  intro fi hf key
  rw [if_pos hb]
  obtain ⟨w⟩ := witness fi hf key
  have offered := Dated.endpointOffer k q c (l.data q c) b hb
    (fun i _ => ledgerActive l q c i) fi hf w.H w.active
  refine ⟨w.v,w.rows,?_⟩
  intro y
  exact (w.physical y).trans (mul_le_mul_of_nonneg_left
    (Dated.ageMix _ q s.2.2.1.val (l.menu fi.f) w.v0 w.xs w.row w.H0 w.H
      w.noEnd w.ages offered w.v y (fun d => w.pos d y)) (by unfold scale; positivity))

#print axioms ledgerActive
#print axioms firstDispatch
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
