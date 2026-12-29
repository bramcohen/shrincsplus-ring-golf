import SignGuardReplay2752

/-! Locality on painted tapes, including the owner. See SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Guard
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752 Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (Within within_mono within_bind within_pure Staged AddressStages)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] run tableBound

def row (D : Finset Query) (j : ℕ) (p : Place) :=
  D.filter (fun q => row2752 q = some (addr j p))

theorem separate (D : Finset Query) (p : Place) (j k : ℕ) (hj : j ≤ 3) (hk : k ≤ 3)
    (ne : j ≠ k) : Disjoint (row D j p) (row D k p) := by
  refine Finset.disjoint_left.mpr ?_
  intro q a b
  have e := Option.some.inj (((Finset.mem_filter.mp a).2).symm.trans (Finset.mem_filter.mp b).2)
  exact ne ((addr_rank j p hj).symm.trans ((congrArg Uniform2752.Reuse.Mask.Addr.rank e).trans
    (addr_rank k p hk)))

theorem disjoint (D : Finset Query) (p : Place) :
    Staged.Apart (row D 3 p) (row D 2 p) (row D 1 p) (row D 0 p) where
  d32 := separate D p 3 2 (by decide) (by decide) (by decide)
  d31 := separate D p 3 1 (by decide) (by decide) (by decide)
  d30 := separate D p 3 0 (by decide) (by decide) (by decide)
  d21 := separate D p 2 1 (by decide) (by decide) (by decide)
  d20 := separate D p 2 0 (by decide) (by decide) (by decide)
  d10 := separate D p 1 0 (by decide) (by decide) (by decide)

variable {D : Finset Query} (v s : MachineState) (cover : Covers D)
  (r : Salt) (a : BitVec 256) (p : Place) (L : Set Query)
  (lock : liftD (C s (freeCells s D)) ⊆ L)

include lock in
theorem lift_row {j : ℕ} {U : Set Query} (sub : (↑(row D j p) : Set Query) ⊆ U) :
    liftD (C s (freeCells s D) ∪ R D j p) ⊆ U ∪ L := by
  rintro q ⟨hq,c|b⟩
  · exact Or.inr (lock ⟨hq,c⟩)
  · exact Or.inl (sub (Finset.mem_filter.mpr ⟨hq,b.2⟩))

include cover in
theorem owner_within (o : ℕ) (h : Hash) :
    Within (↑D : Set Query) h (TargetStages.owner v r a p o) := by
  have site : Sites (fun z => z.pc = 0x1450 ∨ z.pc = 0x136c) h (ownerStart v r a p o)
      (↑D : Set Query) := fun z _ _ _ _ _ => cover z
  unfold TargetStages.owner
  exact within_bind _ _ (site.within CYCLE_LIMIT .refl) (within_pure _ _ _)

include cover lock in
theorem locality (x : Query → BitVec 256) :
    (S v r a).Local p L x (row D 3 p) (row D 2 p) (row D 1 p) (row D 0 p) where
  w3 ω := by
    refine within_mono (lift_row s p L lock (j := 3) (fun _ e => e)) _ ?_
    exact AddressStages.select_within p.2.2.1
      (within_row s p 3 (by decide) ((program v).ht2 p.2.2.2)
        (tree_within v cover .ht2 0 (fun c : Fin 512 => (0,0,c,p.2.2.2)) 0))
  w2 ω o := by
    refine within_mono (lift_row s p L lock (j := 2) (fun _ e => Or.inr e)) _ ?_
    exact AddressStages.select_within p.2.1
      (within_row s p 2 (by decide) ((program v).ht1 p.2.2 o)
        (tree_within v cover .ht1 o (fun b : Fin 992 => (0,b,p.2.2)) 0))
  w1 ω o := by
    refine within_mono (lift_row s p L lock (j := 1) (fun _ e => Or.inr e)) _ ?_
    exact AddressStages.select_within p.1
      (within_row s p 1 (by decide) ((program v).ht0 p.2 o)
        (tree_within v cover .ht0 o (fun i : Fin 512 => (i,p.2)) 0))
  w0 ω o := by
    refine within_mono (lift_row s p L lock (j := 0) (fun _ e => Or.inr e)) _ ?_
    exact within_row s p 0 (by decide) (TargetStages.owner v r a p o)
      (owner_within v cover r a p o)

end
end Alias29.U2752.Signer.Scan.TargetStages.Guard
