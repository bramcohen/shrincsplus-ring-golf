import Uniform2754IncompleteWaveLegEntry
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
namespace Leg

theorem unique {l r : Leg n} (u : l.u = r.u) (z : l.z = r.z) (X : l.c.X = r.c.X)
    (J : l.late = r.late) (R : l.c.reused = r.c.reused) (L : l.c.ordinary = r.c.ordinary) :
    l = r := by
  have Z : l.c.Z = r.c.Z := by rw [l.recover,r.recover,J,z,X,R,L]
  have O : l.c.O = r.c.O := by rw [l.owners,r.owners,u]
  have I : l.c.I = r.c.I := by rw [l.live,r.live,u]
  have W : l.c.W = r.c.W := by rw [l.repairs,r.repairs,z]
  have aux {a b : Transfer n} (o : a.O = b.O) (i : a.I = b.I) (w : a.W = b.W)
      (x : a.X = b.X) (t : a.Z = b.Z) : a = b := by
    cases a
    cases b
    rw [Transfer.mk.injEq]
    exact ⟨o,i,w,x,t⟩
  have c := aux O I W X Z
  cases l
  cases r
  simp only [Leg.mk.injEq]
  exact ⟨u,z,c⟩

def fee (l : Leg n) (B : ℕ) (p : ℚ≥0) :=
  stageFee (blocks B) (waveSpec B) l.u l.z l.c.reused l.c.ordinary p

def nextFee (l : Leg n) (B : ℕ) : ℚ≥0 :=
  l.c.X.card.factorial * (nextTable B ⟨l.c.I.card,l.c.X.card,l.c.Z.card,0,0⟩ *
    l.c.Z.card.factorial)

variable {ι : Type}

theorem billLe (B : ℕ) (branch : B = 28 ∨ B = 32) (small : n ≤ 28)
    (I J : Finset (Fin n)) (A : Finset ι) (l : ι → Leg n) (p : ι → ℚ≥0)
    (valid : ∀ j ∈ A, (l j).Valid B)
    (names : ∀ j ∈ A, (l j).early = I ∧ (l j).late = J)
    (rest : ∀ C ⊆ A, ∀ w : Leg n, (∀ j ∈ C, l j = w) → ∑ j ∈ C, p j ≤ w.nextFee B) :
    ∑ j ∈ A, (l j).fee B (p j) ≤ bill B I.card J.card := by
  rcases A.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]; exact zero_le
  have size : I.card + J.card ≤ 28 := by
    have d := (l j).disjoint (valid j hj)
    rw [(names j hj).1,(names j hj).2] at d
    rw [←card_union_of_disjoint d]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact small)
  let nz : ι → Prop := fun i => (l i).z.fixed (l i).c.reused ≠ 0
  let _ : DecidablePred nz := fun _ => Classical.propDecidable _
  let C := A.filter nz
  have sub : C ⊆ A := filter_subset nz A
  rw [←sum_subset sub (show ∀ i ∈ A, i ∉ C → (l i).fee B (p i) = 0 from by
    intro i hi ni
    have h : (l i).z.fixed (l i).c.reused = 0 := not_not.mp (fun ne => ni ((mem_filter (p := nz)).mpr ⟨hi,ne⟩))
    simp only [fee,stageFee,recordFee,h,zero_mul,mul_zero])]
  refine entryFeeLe B branch I J size C (fun i => (l i).index B)
    (fun i => (l i).u) (fun i => (l i).z) (fun i => (l i).c.reused)
    (fun i => (l i).c.ordinary) (fun i => (l i).oldest B) p ?_ ?_
  · intro i hi
    rw [←(names i (sub hi)).1,←(names i (sub hi)).2]
    exact (l i).entered branch small (valid i (sub hi)) ((mem_filter (p := nz)).mp hi).2
  intro D sd w t f r d o key
  rcases D.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,sum_empty]; exact zero_le
  obtain ⟨idx,ua,za,ra,da,_⟩ := key a ha
  rw [←idx,←da,(l a).tailEq B small]
  refine rest D (Subset.trans sd sub) (l a) ?_
  intro i hi
  obtain ⟨ix,ui,zi,ri,di,_⟩ := key i hi
  exact unique (ui.trans ua.symm) (zi.trans za.symm)
    (congrArg BlockIndex.X (ix.trans idx.symm))
    ((names i (sub (sd hi))).2.trans (names a (sub (sd ha))).2.symm)
    (ri.trans ra.symm) (di.trans da.symm)

#print axioms billLe
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
