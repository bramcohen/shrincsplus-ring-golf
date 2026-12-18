import Uniform2754HighSourceOrbitFirstRoleFlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {a : ℕ}
def places (p : Tapes (Fin n)) (s : Site) (a t : ℕ) :=
  Wave.localKnown p ⟨s,false⟩ (t+1) (t+1-a) 0 (size (t+1-a)) ∪
    univ.image (fun i => step (p.pos i t) (!(p.dir i t)))

def quoteSites (n a t : ℕ) := Wave.window n (firstU n) (46-(t+1)) (2^(t+1-a)) + n

theorem placesCap (p : Tapes (Fin n)) (s : Site) (a : ℕ) (ht : t<44)
    (lo : 29 ≤ n) (hi : n≤73) : (places p s a t).card ≤ quoteSites n a t := by
  have z := Wave.Cyclic.spanFirst p ⟨s,false⟩ (forecast n lo (by omega)).valid
    (allBooks n lo hi) (46-(t+1)) (by omega) (t+1-a) 0 (2^(t+1-a))
  rw [show 46-(46-(t+1))=t+1 by omega] at z
  simp only [Nat.cast_pow,Nat.cast_ofNat] at z
  refine (card_union_le _ _).trans (Nat.add_le_add z (card_image_le.trans ?_))
  simp

theorem validPlace {b : Bucket n} (earlier : a≤t) (ht : t<44) (s : Site)
    (start : (Event.path k x).site a=s) (e : Event.valid k b x t) :
    Sibling (Event.path k x) t ∈ places (Event.tapes k b) s a t := by
  rcases e with joined | ⟨i,z,_⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [show 46-(t+1)=45-t by omega]
      exact joined
    let w := Event.path k (flip t x)
    have eq : w.site a=s := (Wide.start k x t _ earlier (by omega : a≤46)).trans start
    have endEq : w.site (a+(t+1-a))=Sibling (Event.path k x) t := by
      rw [show a+(t+1-a)=t+1 by omega]
      exact endFlip (by omega) _ _
    have z := tapeReach w.site w.dir w.follows a (t+1-a)
    rw [eq,endEq] at z
    obtain ⟨l,u,v,h⟩ := z
    refine ⟨l,u,by omega,?_⟩
    simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false] at h ⊢
    omega
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,z⟩)

theorem stepBound (b : Bucket n) {H : Ticket → Prop} (v : Exposed k a H)
    (earlier : a≤t) (ht : t<44) (lo : 29 ≤ n) (hi : n≤73) :
    probability (fun x => H x ∧ Event.valid k b x t) ≤
    probability H * (quoteSites n a t / 2^(min 11 (t+1-a))) := by
  let w := (quoteSites n a t:ℚ)/2^(min 11 (t+1-a))
  rw [←atPinSum k _ a,←atPinSum k H a,sum_mul]
  refine sum_le_sum fun s _ => ?_
  let P := fun x => H x ∧ (Event.path k x).site a=s
  let D := places (Event.tapes k b) s a t
  have m := v.both (exposedSite k (by omega : a≤46) s)
  let u := probability P * (1/2^(min 11 (t+1-a)))
  refine le_trans (bucketUnion _ D (fun y x => P x ∧ Sibling (Event.path k x) t=y)
    (fun _ => u) ?_ (fun y _ => alternatePin m earlier (by omega) y)) ?_
  · intro x e
    exact ⟨_,validPlace earlier ht s e.2 e.1.2,⟨e.1.1,e.2⟩,rfl⟩
  rw [sum_const,nsmul_eq_mul]
  have z : 0 ≤ u := mul_nonneg (probNN _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (placesCap _ s a ht lo hi)) z).trans ?_
  change (quoteSites n a t:ℚ) * (probability P * _) ≤ probability P * _
  exact le_of_eq (by ring)
#print axioms stepBound
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
