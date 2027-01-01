import Uniform2752NonceFreshSplit

/-! NoncePhysicalFixed2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
variable {D : Finset Query} (sk : SecretKey)

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)

theorem place_eq_off {sz : Sizes} {K : Type} {n : ℕ} {f : Fin n → Family sz K}
    {d : Deep sz K} {bg t u : Query → BitVec 256} {q : Query}
    (left : Place f d bg sk t) (right : Place f d bg sk u)
    (ng : ¬ Gen sk q) (off : q ∉ freeP f d sk) : t q = u q := by
  have no : q ∉ N0 d (N1 f) := fun hit => off (Finset.mem_filter.mpr ⟨hit,ng⟩)
  cases e : deepAt d q with
  | some c =>
    have ex : ¬ (kind d c.1 = .seed ∨ c.2 ≠ gen d c.1) := fun h =>
      no (Finset.mem_union.mpr (.inl ((mem_Ndeep d).mpr ⟨c,e,h⟩)))
    have ns : kind d c.1 ≠ .seed := fun h => ex (.inl h)
    have eq : c.2 = gen d c.1 := Classical.byContradiction fun h => ex (.inr h)
    exact (left.1 q c e ns eq).trans (right.1 q c e ns eq).symm
  | none =>
    cases g : gateAt f q with
    | some c =>
      have pres : (f c.1).Presc c.2 := by
        by_contra h
        exact no (Finset.mem_union.mpr (.inr ((mem_N1 f).mpr ⟨c,g,h⟩)))
      exact (left.2.1 q c g pres).trans (right.2.1 q c g pres).symm
    | none => exact (left.2.2 q e g ng).trans (right.2.2 q e g ng).symm

theorem saltAddress {q : Query} (s : Salt q) (same : candA q = sk.toNat % 2^128) :
    q = saltQuery sk (saltPayload q) := by
  refine Prod.ext s.1 ?_
  apply BitVec.eq_of_toNat_eq
  rw [salt_value,saltPayload,BitVec.toNat_ofNat]
  unfold candA at same
  have lo := s.2.1
  have hi := s.2.2
  omega

theorem deepAddress {sz : Sizes} {K : Type} (d : Deep sz K) {q : Query} {c : DCell}
    (e : deepAt d q = some c) : q = deepQuery c := by
  obtain ⟨_,zero,val⟩ := deepAt_some d e
  exact Prod.ext zero (BitVec.eq_of_toNat_eq (val.symm.trans (encode_eq c)))

theorem seedAddress (c : DCell) (z : c.2.2.val = 0)
    (eq : candS (deepQuery c) = sk.toNat / 2^128) : c = seedCell sk c.1 := by
  have low : (deepQuery c).2.toNat % 256 = 231 := by rw [← encode_eq,deep_low]
  have nc : ¬ Coef (deepQuery c) := by intro h; have := h.2.1; omega
  rw [candS,if_neg nc,← encode_eq] at eq
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ (Fin.ext z)
  apply Fin.ext
  change c.2.1.val = sk.toNat / 2^128
  have hr := c.1.2.1.property
  simp only [cellVal,Bottom.packet,Bottom.serial,z] at eq
  omega

#print axioms place_eq_off
#print axioms saltAddress
#print axioms deepAddress
#print axioms seedAddress
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
