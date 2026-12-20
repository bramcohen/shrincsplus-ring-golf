import Uniform2754IncompleteTerminalOffset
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x : Ticket} {j d : ℕ} {y : ℤ} {bs : List Bool} {v : Role}

def markerRole (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) (bits : List Bool) : Role :=
  ⟨j+1-B+d,1024+offset (!(turnAt B (origin bs) j)) d (sibling B bs j).val y,bits⟩

theorem normalized (lo : 36 ≤ B) (lj : B ≤ j) (hd : j+1+d ≤ 45)
    (z : contact k B r x v) (eq : bs = readBits r B (46-B))
    (m : Partial.markAt (Event.path k x) (Event.path k r) j d y) :
    v = markerRole B bs j d y (readBits x (j+1+d) (46-(j+1+d))) := by
  obtain ⟨q,l,u,a,p⟩ := repairRole lo lj hd z m
  have sm := size_mono (show j+1-B ≤ 9 by omega)
  change size (j+1-B) ≤ 512 at sm
  have w : ((sibling B bs j).val : ℤ) = q := by
    rw [brother (k:=k) lj (by omega) eq]
    unfold Geometry.same at a
    simp only [normal,siteAt]
    omega
  have tr := targetTracks k r (B:=B) (by omega)
  have dir : turnAt B (origin bs) j = (Event.path k r).dir j := by
    rw [eq]
    exact tr.dir lj (by omega)
  rw [markerRole,w,dir]
  exact p

local instance : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000
def markerMenu (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) :=
  (words (46-(j+1+d))).image (markerRole B bs j d y)

theorem menuMem (lo : 36 ≤ B) (lj : B ≤ j) (hd : j+1+d ≤ 45)
    (z : contact k B r x v) (eq : bs = readBits r B (46-B))
    (m : Partial.markAt (Event.path k x) (Event.path k r) j d y) :
    v ∈ markerMenu B bs j d y := by
  rw [normalized lo lj hd z eq m]
  exact mem_image_of_mem (markerRole B bs j d y) (wordsMem (readBitsOk x (j+1+d) (46-(j+1+d))).1)

theorem wordsSum (l : ℕ) :
    (∑ a ∈ words l, (1:ℚ)/2^a.length) ≤ 1 := by
  have n (a : List Bool) (ha : a ∈ words l) : a.length = l := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    exact List.length_ofFn
  have c : (words l).card ≤ 2^l := by
    refine card_image_le.trans ?_
    simp
  rw [sum_congr rfl (g:=fun _ => (1:ℚ)/2^l) (fun a ha => by rw [n a ha]),sum_const,
    nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast c

theorem menuSum (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) :
    (∑ a ∈ markerMenu B bs j d y, (1:ℚ)/2^a.bits.length) ≤ 1 := by
  have inj : Function.Injective (markerRole B bs j d y) := fun _ _ eq => congrArg Role.bits eq
  rw [markerMenu,sum_image inj.injOn]
  exact wordsSum _

#print axioms menuMem
#print axioms menuSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
