import Uniform2754IncompleteWaveKey
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (groupOf monsOf)
open _root_.Uniform2754.IncompleteBlockFold (Mon)

theorem fixedLabeled (s : Scheme) (A : Finset (Fin n)) (z : Slip n)
    (m : z ∈ s.slips A) (R : Finset (Fin n)) (sub : R ⊆ z.names) :
    z.fixed R ≤ labeled s.price (z.part true).card (z.part false).card R.card := by
  have r : R ∈ z.names.powersetCard R.card := mem_powersetCard.mpr ⟨sub,rfl⟩
  refine le_trans (single_le_sum (f := z.fixed) (fun _ _ => zero_le) r) ?_
  refine le_trans (z.fixedSum (Scheme.available m).2 _) ?_
  refine le_trans ?_ ((Scheme.slipCost s A (z.part true) (z.part false) R.card).trans
    (Scheme.costLe testFee testFeeLe _ _ _ _))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) m)
  rw [Slip.cell,if_pos ⟨rfl,rfl⟩]

namespace Stage
variable (u : Stage n)

def monomial (B : ℕ) (pen : ℚ≥0) (z : Slip n) (R : Finset (Fin n)) : Mon :=
  let s := repairs capacity28 B 28 pen u.good u.M u.owners.card
  ⟨z.names.card,R.card,(z.part true).card,s.price z.names.card R.card (z.part true).card⟩

theorem sparse {B : ℕ} {pen : ℚ≥0} {z : Slip n} {R : Finset (Fin n)}
    (small : n ≤ 28) (choice : z ∈ u.choices B pen) (sub : R ⊆ z.names)
    (pos : z.fixed R ≠ 0) (lo hi : ℕ) :
    u.monomial B pen z R ∈
      (groupOf capacity28 B 28 29 lo hi pen).mons u.good u.M u.owners.card := by
  let s := repairs capacity28 B 28 pen u.good u.M u.owners.card
  obtain ⟨free,sep⟩ := u.free choice
  have size := card_le_card free
  rw [card_compl,Fintype.card_fin] at size
  have h := fixedLabeled s u.ownersᶜ z choice R sub
  rw [labeled,←Slip.sizeParts sep] at h
  have nz : s.price z.names.card R.card (z.part true).card ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at h
    exact pos (le_antisymm h zero_le)
  have mem : u.monomial B pen z R ∈ monsOf s.price 29 u.owners.card :=
    (memMons _ _ _ _).mpr ⟨show z.names.card ≤ 29-u.owners.card by omega,
      card_le_card sub,card_le_card (z.subNames true),nz,rfl⟩
  simp only [s,repairs,maskSchemePrice,slotPrice] at mem
  exact mem

#print axioms sparse
end Stage
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
