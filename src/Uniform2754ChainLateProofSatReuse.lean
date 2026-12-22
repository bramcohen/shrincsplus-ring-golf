import Uniform2754ChainLateProofSatRunBlock
import Uniform2754ChainLateProofSatReprice

namespace Uniform2754.DirectKernel

theorem massCap (h f c n : ℕ) (le : _root_.Uniform2754.DirectKernel.profileLength c ≤ n) :
    _root_.Uniform2754.DirectKernel.profileMass h f c ≤ (1+max (8*h) (2*f))^n := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < 1 + max (8*h) (2*f)) le)
  simp only [_root_.Uniform2754.DirectKernel.profileMass,_root_.Uniform2754.DirectKernel.profileLength,pow_add]
  repeat' first | apply Nat.mul_le_mul | apply Nat.pow_le_pow_left
  all_goals omega

end Uniform2754.DirectKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1000000

def BatchPlan.resize (p : BatchPlan) (bits : ℕ) := {p with bits := bits}

theorem Common.resizeOne {c : Common} {p : BatchPlan} {u b n j : ℕ} {r : RowKey}
    (h : c.One p u b n j r) (hb : b ≠ 0) (hu : num u b ≠ 0)
    {u' b' : ℕ} (hb' : b' ≠ 0) (hu' : num u' b' ≠ 0) (bits : ℕ) :
    c.One (p.resize bits) u' b' n j r := by
  simpa only [One,BatchPlan.resize,_root_.Uniform2754.DirectKernel.profileQuota,cut,hb,hu,hb',hu',if_false] using h

abbrev ChannelRows := Bool → ℕ → ℕ → ℕ → ℕ → ℕ

def Jobs.tune (J : Jobs) (R : ChannelRows) (words : ℕ → ℕ) (bits : ℕ) : Jobs :=
  {J with
    bank := {J.bank with words := words}
    tables := fun i k => {J.tables i k with rates := R i k}
    plans := fun g => (J.plans g).resize bits}

def Jobs.Support (J : Jobs) (R : ChannelRows) (i : Bool) (k top : ℕ) :=
  ∀ d ≤ top, ∀ e ≤ d, _root_.Uniform2754.DirectKernel.required (4*(k+d+1)) (R i k d e) =
    _root_.Uniform2754.DirectKernel.required (4*(k+d+1)) ((J.tables i k).rates d e)

instance (J : Jobs) (R : ChannelRows) (i : Bool) (k top : ℕ) :
    Decidable (J.Support R i k top) := by unfold Jobs.Support; infer_instance

def roomFor (u b n bits q top : ℕ) :=
  2*((den u b*(16*radix b))^top * 2^q) *
    (1+max (8*(den u b/2048)) (2*num u b))^n < 2^bits

theorem Jobs.reuse {J : Jobs} {S : Store} {u b n g : ℕ} {R : ChannelRows}
    (h : J.Group S u b n g) (hb : b ≠ 0) (hu : num u b ≠ 0)
    {u' b' bits : ℕ} (hb' : b' ≠ 0) (hu' : num u' b' ≠ 0) (pos : 0 < bits)
    (room : roomFor u' b' n bits (J.table g).bits (J.plans g).top)
    (support : J.Support R (J.common g).rep.i (J.common g).rep.w.k (J.plans g).top)
    (words : ℕ → ℕ) (data : ℕ) :
    (J.tune R words bits).Group (S.reprice data) u' b' n g := by
  obtain ⟨⟨_,hk,lo,_,ready⟩,each⟩ := h
  refine ⟨⟨pos,hk,?_,?_,?_⟩,fun j hj => Common.resizeOne (each j hj) hb hu hb' hu' bits⟩
  · simpa only [tune,BatchPlan.resize,cut,hb,hb',if_false] using lo
  · intro a ha
    have len := (each a ha).2.2.2.2.2.2.1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (_root_.Uniform2754.DirectKernel.massCap _ _ _ n len)) room
  intro d hd
  obtain ⟨hg,hs,mask⟩ := ready d hd
  refine ⟨hg,?_,?_⟩
  · have eq : ∀ a w j, seed n b' a w j = seed n b a w j := by
      intro a w j
      simp only [seed,depth,hb,hb',false_or]
    rw [eq]
    exact hs
  intro e he hearly hlate
  simp only [tune,table,addresses,support d hd e he]
  exact mask e he hearly hlate

#print axioms Jobs.reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
