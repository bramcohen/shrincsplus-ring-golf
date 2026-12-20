import Uniform2754IncompleteWaveLegBill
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
open _root_.Uniform2754.IncompleteRows (blocks)
open _root_.Uniform2754.IncompleteBlockFold (seed Cut)
open _root_.Uniform2754.IncompleteSeedForm (virt)
namespace Leg
variable {ι : Type}

structure Links (t l : Leg n) : Prop where
  centers : l.u.centers = t.c.I
  fresh : l.u.fresh ∪ l.z.part true = t.c.X
  late : l.late = t.c.Z

theorem seedEq (l : Leg n) (empty : l.c.X = ∅) :
    l.nextFee 32 = l.c.Z.card.factorial * virt l.c.I.card l.c.Z.card := by
  simp [nextFee,nextTable,seed,empty,mul_comm]

theorem linkedEntry {t l : Leg n} (link : t.Links l) (ok : l.Valid 32) (small : n ≤ 28)
    (pos : l.z.fixed l.c.reused ≠ 0) :
    (l.index 32).Valid (blocks 32) ⟨t.c.I.card,t.c.X.card,t.c.Z.card,0,0⟩ t.c.X t.c.Z ∧
      (l.index 32).Fits 32 t.c.I t.c.X l.u l.z l.c.reused l.c.ordinary := by
  have h := l.entered (Or.inr rfl) small ok pos
  have a := h.valid
  have b := h.fits
  have y : l.oldest 32 = ∅ := rfl
  have x : l.early \ l.u.centers = t.c.X := by
    rw [early,union_sdiff_cancel_left l.earlySplit.1,link.fresh]
  have size : l.early.card - l.u.centers.card = t.c.X.card := by
    rw [←card_sdiff_of_subset h.centers,x]
  rw [x,y,sdiff_empty,entryState,card_empty,Nat.sub_zero,size,link.centers,link.late] at a
  rw [x,link.centers] at b
  exact ⟨a,b⟩

theorem nextLe (t : Leg n) (small : n ≤ 28) (A : Finset ι) (l : ι → Leg n)
    (p : ι → ℚ≥0) (valid : ∀ j ∈ A, (l j).Valid 32)
    (links : ∀ j ∈ A, t.Links (l j))
    (rest : ∀ C ⊆ A, ∀ w : Leg n, (∀ j ∈ C, l j = w) → ∑ j ∈ C, p j ≤ w.nextFee 32) :
    ∑ j ∈ A, (l j).fee 32 (p j) ≤ t.nextFee 28 := by
  let nz : ι → Prop := fun i => (l i).z.fixed (l i).c.reused ≠ 0
  let _ : DecidablePred nz := fun _ => Classical.propDecidable _
  let C := A.filter nz
  have sub : C ⊆ A := filter_subset nz A
  rw [←sum_subset sub (show ∀ i ∈ A, i ∉ C → (l i).fee 32 (p i) = 0 from by
    intro i hi ni
    have h : (l i).z.fixed (l i).c.reused = 0 := not_not.mp (fun ne => ni ((mem_filter (p := nz)).mpr ⟨hi,ne⟩))
    simp only [fee,stageFee,recordFee,h,zero_mul,mul_zero])]
  let s : Cut := ⟨t.c.I.card,t.c.X.card,t.c.Z.card,0,0⟩
  have eq : t.nextFee 28 = orders s * shortFold 32 s := by
    change (t.c.X.card.factorial : ℚ≥0) * (shortFold 32 s * t.c.Z.card.factorial) = _
    simp only [orders,s,Nat.factorial_zero,Nat.cast_one,mul_one]
    ring
  rw [eq]
  have fit (j) (hj : j ∈ C) := linkedEntry (links j (sub hj)) (valid j (sub hj))
    small ((mem_filter (p := nz)).mp hj).2
  refine blockFeeLe (blocks 32) (nextTable 32) s (waveSpec 32) (by decide) (by decide)
    rfl 32 rfl t.c.I t.c.X t.c.Z rfl rfl rfl C (fun j => (l j).index 32)
    (fun j => (l j).u) (fun j => (l j).z) (fun j => (l j).c.reused)
    (fun j => (l j).c.ordinary) p (fun j hj => (fit j hj).1) (fun j hj => (fit j hj).2) ?_
  intro D sd w u f r d key
  rcases D.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,sum_empty]; exact zero_le
  obtain ⟨idx,ua,za,ra,da⟩ := key a ha
  rw [←idx,←da,(l a).tailEq 32 small]
  refine rest D (Subset.trans sd sub) (l a) ?_
  intro i hi
  obtain ⟨ix,ui,zi,ri,di⟩ := key i hi
  exact unique (ui.trans ua.symm) (zi.trans za.symm)
    (congrArg BlockIndex.X (ix.trans idx.symm))
    ((links i (sub (sd hi))).late.trans (links a (sub (sd ha))).late.symm)
    (ri.trans ra.symm) (di.trans da.symm)

#print axioms seedEq
#print axioms nextLe
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
