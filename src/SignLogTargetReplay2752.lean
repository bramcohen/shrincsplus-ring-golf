import SignLogTargetDomain2752

/-! Replay and locality for every incoming target and painted tape.
See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Within within_mono within_bind within_pure AddressStages Staged)
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] message tableBound

variable {D : Finset Query} (sk : SecretKey) (m : Message) (s : MachineState) (cover : Covers D)

include cover in
theorem tree_within {L : Type} (l : Alias29.U2752.Signer.Scan.Attached.Layer) (t : ℕ)
    (x : L → Place) (i : L) (v : MachineState) (g : Hash) :
    Within (↑D : Set Query) g (fromLeaf (fun j => run v l t (x j)) i l) := by
  unfold fromLeaf
  apply within_bind
  · exact Uniform2752.SignRows.Record.within (machine_within cover (stop l) CYCLE_LIMIT (start v (x i) t l) g) _
  · exact within_pure _ _ _

include cover in
theorem owner_within (r : Salt) (a : BitVec 256) (p : Place) (o : ℕ)
    (v : MachineState) (g : Hash) : Within (↑D : Set Query) g (owner v r a p o) := by
  unfold owner
  exact within_bind _ _ (machine_within cover _ _ _ _) (within_pure _ _ _)

variable (p : Place)

section
include cover
variable {h : Hash}

theorem top : Within (liftD (C s D ∪ R D 3 p)) h ((model sk m).ht2 p.2.2.2) :=
  segment_within sk m s cover p 3 (by decide) (fun v => (program v).ht2 p.2.2.2)
    (tree_within cover .ht2 0 (fun c : Fin 512 => (0,0,c,p.2.2.2)) 0)

theorem middle (t : ℕ) : Within (liftD (C s D ∪ R D 2 p)) h ((model sk m).ht1 p.2.2 t) :=
  segment_within sk m s cover p 2 (by decide) (fun v => (program v).ht1 p.2.2 t)
    (tree_within cover .ht1 t (fun b : Fin 992 => (0,b,p.2.2)) 0)

theorem bottom (t : ℕ) : Within (liftD (C s D ∪ R D 1 p)) h ((model sk m).ht0 p.2 t) :=
  segment_within sk m s cover p 1 (by decide) (fun v => (program v).ht0 p.2 t)
    (tree_within cover .ht0 t (fun i : Fin 512 => (i,p.2)) 0)

theorem last (r : Salt) (a : BitVec 256) (t : ℕ) :
    Within (liftD (C s D ∪ R D 0 p)) h ((model sk m).owner r a p t) :=
  segment_within sk m s cover p 0 (by decide) (fun v => (program v).owner r a p t)
    (owner_within cover r a p t)

theorem regions : (model sk m).Regions s (C s D) (R D) where
  top _ q := top sk m s cover q
  middle x q t := by
    refine within_mono (liftD_mono ?_) _ (middle sk m s cover q t)
    rintro d (e|e)
    · exact Or.inl (Or.inl e)
    · exact Or.inr e
  bottom x q t := by
    refine within_mono (liftD_mono ?_) _ (bottom sk m s cover q t)
    rintro d (e|e)
    · exact Or.inl (Or.inl (Or.inl e))
    · exact Or.inr e
  noMsgC := noMsgC s
  noMsgR := noMsgR s

theorem replay : ReplayFacts s (visit sk m) (S sk m) (C s D) (R D) :=
  (model sk m).replay s _ _ (regions sk m s cover)

theorem rowsCover (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)
    (rows : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark (visit sk m) (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a q, selectPhys mark fs a = some q →
        StageRows (s := s) (S := S sk m) (C := C s D) (R := R D) n fs x a q) :
    RowsCover2752 s mark (visit sk m) lost (C s D) (R D) :=
  rowsCover_of_tail (replay sk m s cover) (tail_of_stageRows rows)

end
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

variable (L : Set Query) (lock : liftD (C s D) ⊆ L)

include lock in
theorem lift_row {j : ℕ} {U : Set Query} (sub : (↑(row D j p) : Set Query) ⊆ U) :
    liftD (C s D ∪ R D j p) ⊆ U ∪ L := by
  rintro q ⟨hq,c|b⟩
  · exact Or.inr (lock ⟨hq,c⟩)
  · exact Or.inl (sub (Finset.mem_filter.mpr ⟨hq,b.2⟩))

include cover lock in
theorem locality (r : Salt) (a : BitVec 256) (x : Query → BitVec 256) :
    (S sk m r a).Local p L x (row D 3 p) (row D 2 p) (row D 1 p) (row D 0 p) where
  w3 _ := within_mono (lift_row s p L lock (j := 3) (fun _ e => e)) _
    (AddressStages.select_within p.2.2.1 (top sk m s cover p))
  w2 _ o := within_mono (lift_row s p L lock (j := 2) (fun _ e => Or.inr e)) _
    (AddressStages.select_within p.2.1 (middle sk m s cover p o))
  w1 _ o := within_mono (lift_row s p L lock (j := 1) (fun _ e => Or.inr e)) _
    (AddressStages.select_within p.1 (bottom sk m s cover p o))
  w0 _ o := within_mono (lift_row s p L lock (j := 0) (fun _ e => Or.inr e)) _
    (last sk m s cover p r a o)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
