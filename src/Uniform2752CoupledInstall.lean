import Uniform2752CoupledTables
import Uniform2754ImagesFill
import HonestSaltWire

/-! `BgForm` and `Background` from the installation.

The installed table differs from the background only at the installed addresses: the
coefficient requests `request seed a` of `Uniform2754ImagesAddress` (by `ImagesFill.untouched`),
and the salt seeds `SaltWire.seed s` of `HonestSaltWire`.  Both are genuine forms:
* `request_gen`: `request seed a` is a coefficient form whose σ candidate is `seed`, so it is
  genuine when `seed` is the high half of `sk`;
* `seed_gen`: `SaltWire.seed s` is a salt form whose α candidate is its words 1–2, so it is
  genuine when those are the low half of `sk`.
* `bg_reduce`: if the table equals `bg` off a set of installed addresses, all genuine, then
  `BgForm` and `Background` hold.
* `images_off`: the Images installation, extended by `bg` off its domain, equals `bg` off the
  coefficient requests when its free words are `bg`.

Assumptions left: that the whole table is the background off these installed addresses (for the
coefficient part, `images_off` gives it), and the seed pairing (installation seed = high half,
salt limbs = low half).
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)



open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Alias29.Images.FieldTree (wirePrf wirePrfHt packHdr0)

theorem block_toNat (s : RiscvZkvm.Rv64.MachineState) (tag lo hi : BitVec 64) :
    (Alias29.Contest.SaltWire.block s tag lo hi).2.toNat =
      tag.toNat + lo.toNat * 2^64 + hi.toNat * 2^128 + (s.getMem 48).toNat * 2^192 +
        (s.getMem 56).toNat * 2^256 + (s.getMem 64).toNat * 2^320 + (s.getMem 72).toNat * 2^384 := by
  unfold Alias29.Contest.SaltWire.block mkQuery
  rw [BitVec.toNat_cast, packWords_toNat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  omega

theorem wirePrf_toNat (b : Bool) (layer word1 idx1 idx2 : ℕ) (sd : BitVec 128) :
    (wirePrf b layer word1 idx1 idx2 sd).2.toNat =
      (packHdr0 1 (if b then 1 else 0) layer idx1 idx2 0 0).toNat +
        (BitVec.ofNat 64 word1).toNat * 2^64 + sd.toNat * 2^128 := by
  unfold wirePrf mkQuery
  rw [BitVec.toNat_cast, packWords_toNat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have h := sd.isLt
  simp only [Nat.shiftRight_eq_div_pow]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  omega

theorem hdr_low (b : ℕ) (layer idx1 idx2 : ℕ) :
    (packHdr0 1 b layer idx1 idx2 0 0).toNat % 256 = 1 ∧
      (packHdr0 1 b layer idx1 idx2 0 0).toNat < 2^64 := by
  refine ⟨?_, (packHdr0 1 b layer idx1 idx2 0 0).isLt⟩
  unfold packHdr0
  rw [BitVec.toNat_ofNat]
  have := Nat.mod_mod_of_dvd (1 % 256 + b % 16 * 2 ^ 8 + layer % 16 * 2 ^ 12 + idx1 % 4096 * 2 ^ 16 +
    idx2 % 32 * 2 ^ 28 + 0 % 128 * 2 ^ 33 + 0 % 2 ^ 24 * 2 ^ 40) (show 256 ∣ 2^64 by norm_num)
  omega

theorem request_gen (sk : SecretKey) (sd : BitVec 128) (a : Alias29.U2754.Images.Address)
    (e : sd.toNat = sk.toNat / 2^128) : Gen sk (Alias29.U2754.Images.request sd a) := by
  right
  have t := wirePrf_toNat false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val sd
  have hl := hdr_low (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val
  have w1 := (BitVec.ofNat 64 a.1.2.1.val).isLt
  have sl := sd.isLt
  have q1 : (Alias29.U2754.Images.request sd a).1 = 0 := rfl
  have tq : (Alias29.U2754.Images.request sd a).2.toNat =
      (packHdr0 1 (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val 0 0).toNat +
        (BitVec.ofNat 64 a.1.2.1.val).toNat * 2^64 + sd.toNat * 2^128 := t
  have co : Coef (Alias29.U2754.Images.request sd a) := ⟨q1, by omega, by omega⟩
  refine ⟨?_, .inl co, ?_⟩
  · rintro ⟨-, s, -⟩
    have := Nat.mod_mod_of_dvd (Alias29.U2754.Images.request sd a).2.toNat (show 256 ∣ 2^64 by norm_num)
    omega
  · unfold candS
    rw [if_pos co]
    omega

theorem seed_gen (sk : SecretKey) (s : RiscvZkvm.Rv64.MachineState)
    (e : (s.getMem 0).toNat + (s.getMem 8).toNat * 2^64 = sk.toNat % 2^128) :
    Gen sk (Alias29.Contest.SaltWire.seed s) := by
  left
  have t := block_toNat s 2 (s.getMem 0) (s.getMem 8)
  have b0 := (s.getMem 0).isLt
  have b8 := (s.getMem 8).isLt
  have b48 := (s.getMem 48).isLt
  have b56 := (s.getMem 56).isLt
  have b64 := (s.getMem 64).isLt
  have b72 := (s.getMem 72).isLt
  have two : (2 : BitVec 64).toNat = 2 := rfl
  rw [two] at t
  have q1 : (Alias29.Contest.SaltWire.seed s).1 = 0 := rfl
  have tq : (Alias29.Contest.SaltWire.seed s).2.toNat = _ := t
  refine ⟨⟨q1, by omega, by omega⟩, ?_⟩
  unfold candA
  omega

variable {sz : Sizes} {K : Type} {m : ℕ}

theorem bg_reduce (fams : Fin m → Family sz K) (Δ : Deep sz K) (sk : SecretKey)
    (T bg : Query → BitVec 256) (Inst : Query → Prop) (hT : ∀ q, ¬ Inst q → T q = bg q)
    (hI : ∀ q, Inst q → Gen sk q) (hb : Δ.bg = bg) :
    BgForm Δ sk T ∧ Background fams bg Δ sk T := by
  constructor
  · intro q _ _ g
    rw [hb]
    exact hT q (fun i => g (hI q i))
  · intro q _ _ _ g
    exact hT q (fun i => g (hI q i))

theorem images_off (sd : BitVec 128) (D : Finset Query)
    (cover : ∀ a, Alias29.U2754.Images.request sd a ∈ D) (r : Alias29.U2754.Images.RawTable)
    (bg : Query → BitVec 256) (q : Query)
    (nq : ¬ ∃ a, Alias29.U2754.Images.request sd a = q) :
    (@dite _ (q ∈ D) (Classical.propDecidable _)
      (fun h => Alias29.U2754.Images.install sd D cover r (fun i => bg i.1) ⟨q, h⟩)
      (fun _ => bg q)) = bg q := by
  split
  · next h =>
    rw [Alias29.U2754.Images.untouched sd D cover r _ ⟨q, h⟩ (fun a e => nq ⟨a, e⟩)]
  · rfl

#print axioms request_gen
#print axioms seed_gen
#print axioms bg_reduce
#print axioms images_off
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
