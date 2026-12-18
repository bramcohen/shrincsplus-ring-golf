import Uniform2754ChainRepairJoint
import Alias29PinFlexFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def width (r : ℕ) := 2^(9-r) - 2
def band (j n : ℕ) := if n = width j then j else j-1
def canonical (j n : ℕ) : Prop :=
  n=width j ∨ (2≤j ∧ n=width (j-1))
theorem classify {j n : ℕ} (small : j≤8) (h : (options 8 j n).Nonempty) :
    canonical j n := by
  obtain ⟨x,m⟩ := h
  obtain ⟨b,rfl⟩ := mem_filter.mp m
  obtain ⟨l,u⟩ := mem_Icc.mp b
  interval_cases j <;> norm_num [canonical,width,Wave.amount,Geometry.size] at u ⊢ <;> omega

theorem legalBand {s : ℕ} {d : Fin 4} {t : Ticket} (h : legal s d t) :
    let r := band t.j t.n
    (t.j=r ∨ (0<r ∧ t.j=r+1)) ∧ t.n=width r ∧
    t.credit (cut s d) = 2^(9-r)-2^(9-cut s d) ∧ r < cut s d := by
  have c := classify t.small h.2.2.1
  have l := t.small
  have p := h.2.2.2
  have e : (t.j=band t.j t.n ∨ (0<band t.j t.n ∧ t.j=band t.j t.n+1)) ∧
      t.n=width (band t.j t.n) := by
    unfold band
    split
    · exact ⟨Or.inl rfl,by assumption⟩
    rename_i u
    have y := c.resolve_left u
    exact ⟨Or.inr ⟨by omega,by omega⟩,y.2⟩
  refine ⟨e.1,e.2,?_⟩
  have y := e.1
  have low : 2 ≤ (2:ℕ)^(9-band t.j t.n) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ 9-band t.j t.n)
  have m := e.2
  unfold width at m
  unfold Ticket.credit at p ⊢
  refine ⟨by omega,?_⟩
  by_contra! bad
  have r := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 9-band t.j t.n ≤ 9-cut s d)
  omega

set_option maxHeartbeats 12000000 in
theorem fees : ∀ i : Fin 7,
    let r := i.val+1
    (options 8 r (width r)).card = 2 ∧
    (options 8 (r+1) (width r)).card = 2^r-1 := by decide +kernel

theorem freshCount {r : ℕ} (l : 1≤r) (h : r≤7) :
    (options 8 r (width r)).card + (options 8 (r+1) (width r)).card = 1+2^r := by
  have f := fees ⟨r-1,by omega⟩
  dsimp only at f
  rw [Nat.sub_add_cancel l] at f
  have u : 0<(2:ℕ)^r := by positivity
  omega
#print axioms legalBand
#print axioms freshCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

