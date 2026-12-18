import Uniform2754ChainDetailedLoaded
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]


theorem denEq (u b k m : ℕ) (hu : Width u) (hb : b < 11) :
    Full.D u b k m = ChainActive.denom b k m := by
  have eq : Full.N u b = Paths.radix b := by
    rcases hu with rfl|rfl|rfl <;> interval_cases b <;> decide +kernel
  unfold Full.D ChainActive.denom
  rw [eq,pow_add,pow_add,mul_pow,mul_pow]
  ring

def norm (b k m : ℕ) := End.S * ChainActive.denom b k m
def factor (u b m : ℕ) := (32768*Full.N u b)^(4-m)*100^27

theorem unitEq (q u b : ℕ) (s : Mix.State) (m : ℕ) (hu : Width u) (hb : b < 11) (hm : m ≤ 4) :
    Selection.volume (config q u b s) = End.F * (factor u b m * (4*norm b s.k m)) := by
  simp only [Selection.volume,config,rates,Full.A,norm,←denEq u b _ _ hu hb,factor]
  have e : Full.D u b s.k 4 = Full.D u b s.k m * (32768*Full.N u b)^(4-m) := by
    unfold Full.D
    rw [mul_assoc _ ((32768*Full.N u b)^m),←pow_add,Nat.add_sub_of_le hm]
  rw [e]
  ring

def ask (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (sw high : Bool) :=
  (Full.amount blob p q u b s i t l sw high:ℚ)/(4*norm b s.k (t+l)) / Group.hFee (Group.spikeH l)^l

theorem units (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (sw : Bool) (hu : Width u) (hb : b<11) (hd : Full.detailed q b s t l)
    (hw : sw = true → t=1 ∧ l=0) :
    route blob p q u b s i t l sw =
      Small.blend (span q b s t l) (s.h-l)
        (ask blob p q u b s i t l sw false) (ask blob p q u b s i t l sw true) := by
  have hs : span q b s t l ≤ 9 := by unfold span ChainCompact.Page.cap;split <;> omega
  have h0 : ¬s.k+(t+l)>8 := not_lt.mpr hd.1
  have eq : route blob p q u b s i t l sw =
      (Full.localPrice blob p q u b s i t l sw:ℚ)/Selection.volume (config q u b s) /
        Group.hFee (Group.spikeH l)^l := by
    cases sw
    · simp [route,offers,ordinary,Mix.unitPrice,Small.waived,pad,Full.prices,Full.P,h0,hd,Full.Z]
    obtain ⟨rfl,rfl⟩ := hw rfl
    simp [route,offers,spike,Small.waived,pad,Full.prices,Full.W,hd,Full.Z,h0]
  have hn : 0 < Full.N u b := by unfold Full.N Small.Packed.alphabet;split_ifs <;> decide
  have hz : (factor u b (t+l):ℚ) ≠ 0 := by unfold factor;positivity
  have hf : (End.F:ℚ) ≠ 0 := by unfold End.F;norm_num
  rw [eq,unitEq q u b s _ hu hb hd.2.1]
  unfold ask
  rw [←End.blend_div,←End.blend_div]
  let v := Full.amount blob p q u b s i t l sw
  change ((factor u b (t+l) * End.line (span q b s t l) (s.h-l) (v false) (v true):ℕ):ℚ) / _ / _ = _
  rw [Nat.cast_mul,End.line_eq _ _ _ _ hs,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [v]
  field_simp
#print axioms units
end
end Uniform2754.ChainDetailed
