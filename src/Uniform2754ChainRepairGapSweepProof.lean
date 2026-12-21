import Uniform2754ChainRepairGapSweepMap
import Uniform2754ChainRepairGapPacketRun

namespace Uniform2754.Packet.Sweep
open Tape Polynomial
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Grid} {t : Spec} {w : List ℕ} {P : ℕ → ℕ → ℕ[X] → Prop}

def poly (a : Grid) (t : Spec) (w : List ℕ) :=
  root a (t.symbolic (takeAt 0 w)) (fun _ => 0)

theorem tracked (hw : ∀ j, takeAt 0 w j ≤ t.maxWeight)
    (h : Grid.Rules P a (t.symbolic (takeAt 0 w))) :
    Grid.Holds P (replay a).1 (poly a t w) ∧
      ∃ z, t.Valid (replay a).2 z (poly a t w) := by
  let R := fun p : Grid.Mark × ℕ => fun y : ℕ[X] =>
    Grid.Holds P p.1 y ∧ ∃ z, t.Valid p.2 z y
  have pr : Preserves R (tagged a) (t.symbolic (takeAt 0 w)) := by
    refine ⟨⟨True.intro,0,Spec.Valid.zero⟩,⟨h.last,1,Spec.Valid.one⟩,?_⟩
    rintro x y b q ⟨e,v,hv⟩ ⟨f,z,hz⟩ j
    exact ⟨h.preserves.step e f j,_,hv.step hz (hw j)⟩
  exact root_rel (a:=a) (f:=fun r => (some (r,a.high r),0)) (g:=fun _ => 0)
    pr (fun r hr => ⟨h.start r hr,0,Spec.Valid.zero⟩)

theorem calculated (a : Grid) (hw : ∀ j, takeAt 0 w j ≤ t.maxWeight) :
    ∃ c, t.Valid c (packet a t.bits t.stride t.degree w) (poly a t w) := by
  let R := fun z : ℕ => fun y : ℕ[X] => ∃ c, t.Valid c z y
  have pr : Preserves R (scale t.bits (t.stride*t.bits) t.mask w)
      (t.symbolic (takeAt 0 w)) := by
    refine ⟨⟨0,Spec.Valid.zero⟩,⟨1,Spec.Valid.one⟩,?_⟩
    rintro x y b q ⟨c,hc⟩ ⟨d,hd⟩ j
    have e := hc.step hd (hw j)
    rw [mul_comm t.bits t.stride] at e
    exact ⟨_,e⟩
  rw [packet,mul_comm ((t.degree+1)*t.stride) t.bits]
  exact root_rel (a:=a) (f:=fun _ => 0) (g:=fun _ => 0)
    pr (fun _ _ => ⟨0,Spec.Valid.zero⟩)

theorem result {c : ℕ} (hw : ∀ j, takeAt 0 w j ≤ t.maxWeight)
    (h : Grid.Rules P a (t.symbolic (takeAt 0 w)))
    (path : replay a = (some (0,0),c))
    (fits : c*(1+t.width*t.maxWeight)^t.degree < t.base) :
    P 0 0 (poly a t w) ∧ ∀ k < t.stride, ∀ d ≤ t.degree,
      Small.Packed.limb t.base (packet a t.bits t.stride t.degree w) (k+t.stride*d) =
        (poly a t w).coeff (k+t.stride*d) := by
  have e := tracked hw h
  rw [path] at e
  obtain ⟨hp,v,hv⟩ := e
  obtain ⟨b,hb⟩ := calculated a hw
  have cert : t.Valid c (packet a t.bits t.stride t.degree w) (poly a t w) :=
    ⟨hv.safe,hb.packet⟩
  exact ⟨hp,fun _ hk _ hd => cert.upper fits hk hd⟩

#print axioms result
end
end Uniform2754.Packet.Sweep
