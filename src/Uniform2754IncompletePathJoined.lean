import Uniform2754IncompletePathAlign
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
namespace PathBill
open _root_.Uniform2754.IncompletePhase
variable {k : Fin 3} {i : ℕ} {P : Sample n → Prop}

def joins (k : Fin 3) (i : ℕ) (z : Sample n) :=
  Joined (Event.tapes k z.1) (45-i) (i+1) (Sibling (Event.path k z.2) i)

def localSites (p : Tapes (Fin n)) (s : Site) (t i : ℕ) :=
  Wave.localKnown p ⟨s,false⟩ (i+1) (i+1-t) 0 (size (i+1-t))

def LocalCap (n : ℕ) :=
  ∀ (p : Tapes (Fin n)) (s : Site) (t i : ℕ), 1 ≤ t → t ≤ i → i < 44 → i+1-t ≤ 11 →
    used t ≤ i/4 → (localSites p s t i).card ≤ tgt n (i+1) (2^(i+1-t))

theorem joinMem {b : Bucket n} {x : Ticket} (le : t ≤ i) (hi : i < 44) (s : Site)
    (start : (Event.path k x).site t = s) (hit : joins k i (b,x)) :
    Sibling (Event.path k x) i ∈ localSites (Event.tapes k b) s t i := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [show 46-(i+1)=45-i by omega]
    exact hit
  let w := Event.path k (flip i x)
  have eq : w.site t = s := (Wide.start k x i _ le (by omega : t ≤ 46)).trans start
  have last : w.site (t+(i+1-t)) = Sibling (Event.path k x) i := by
    rw [show t+(i+1-t)=i+1 by omega]
    exact endFlip (by omega) _ _
  have z := tapeReach w.site w.dir w.follows t (i+1-t)
  rw [eq,last] at z
  obtain ⟨l,u,v,h⟩ := z
  refine ⟨l,u,by omega,?_⟩
  simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false] at h ⊢
  omega

theorem Past.joinPrice (m : Past k t P) (cap : LocalCap n) (lo : 1 ≤ t) (le : t ≤ i)
    (hi : i < 44) (short : i+1-t ≤ 11) (fresh : used t ≤ i/4) :
    probability (fun z => P z ∧ joins k i z) ≤
      probability P * ((tgt n (i+1) (2^(i+1-t)) : ℚ) / 2^(i+1-t)) := by
  apply m.onHelpers (joins k i)
  intro b H e
  rw [←atPinSum k _ t,←atPinSum k H t,sum_mul]
  refine sum_le_sum fun s _ => ?_
  let Q := fun x => H x ∧ (Event.path k x).site t=s
  let D := localSites (Event.tapes k b) s t i
  have a := e.both (exposedSite k (by omega : t ≤ 46) s)
  let u := probability Q * (1/2^(i+1-t))
  refine le_trans (bucketUnion _ D (fun y x => Q x ∧ Sibling (Event.path k x) i=y)
    (fun _ => u) ?_ (fun y _ => ?_)) ?_
  · intro x h
    exact ⟨_,joinMem le hi s h.2 h.1.2,⟨h.1.1,h.2⟩,rfl⟩
  · simpa only [min_eq_right short] using alternatePin a le (by omega) y
  rw [sum_const,nsmul_eq_mul]
  have z : 0 ≤ u := mul_nonneg (probNN _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap _ s t i lo le hi short fresh)) z).trans ?_
  change _ * (probability Q * _) ≤ probability Q * _
  exact le_of_eq (by ring)

#print axioms Past.joinPrice
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
