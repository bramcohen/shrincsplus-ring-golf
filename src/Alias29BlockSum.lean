import Alias29SelectPack
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 15000
set_option exponentiation.threshold 3000
def blockEntry (u b q : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) (r i : ℕ) :=
  let a := i%29
  let c := i/29
  let t := z.k+a+c
  if t ≤ q then blockFee b (starts u b) q r z.k a c z tag F /
    ((16*(radix b:ℚ))^t * (den u b:ℚ)^t)
  else 0
def blockSum (u b q : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) (r : ℕ) :=
  let v := selectCode u b q z place
  ∑ i ∈ range 841, (unpack place v i:ℚ) * blockEntry u b q z tag F r i

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
  (tag : ℕ → ℕ → Bool) (F : Next) (r : ℕ)
theorem byFrame (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (h : validTag o.count.k tag) (f : Frame g) :
    f.selection b u o * result o f tag F r (starts u b) / (16*(radix b:ℚ))^f.active.card =
      (numerator o u f : ℚ) * blockEntry u b (Fintype.card H) o.count tag F r (addr f) := by
  have hc := card_le_univ f.active
  have ht := f.totalCard o
  have ha : Fintype.card f.Early < 29 := by omega
  have hi : addr f % 29 = Fintype.card f.Early := by unfold addr; omega
  have hj : addr f / 29 = Fintype.card f.Late := by unfold addr; omega
  have hp : (0:ℚ) < den u b := by exact_mod_cast (rateInfo hu hb).1
  have hs : starts u b ≤ 4 := by unfold starts; split_ifs <;> decide
  rw [blockResult o f tag F r _ hs h hq,exactNum o hu hb]
  simp only [blockEntry,hi,hj,← ht,hc,if_true]
  have hp' : (0:ℚ) < radix b := by exact_mod_cast (limits b).1
  field_simp

theorem combineBlock (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (h : validTag o.count.k tag) :
    (∑ f : Frame g, f.selection b u o *
      Frame.combo b (f.atoms (starts u b)) true
        (Mode.together o f tag (ordinaryPay b o.count.k r F) (extraPay b o.count.k F)) /
        (16*(radix b:ℚ))^f.active.card) =
    blockSum u b (Fintype.card H) o.count tag F r := by
  trans ∑ f : Frame g, (numerator o u f:ℚ) * blockEntry u b (Fintype.card H) o.count tag F r (addr f)
  · exact sum_congr rfl fun f _ => byFrame o tag F r hu hb hq h f
  have bound (f : Frame g) : addr f ≤ 840 := by
    have := f.totalCard o
    have hc := card_le_univ f.active
    unfold addr
    omega
  rw [Frame.byDegree (numerator o u) addr _ 840 bound,blockSum]
  exact sum_congr rfl fun i hi => by rw [selectAt o hu hb hq i (mem_range.mp hi)]
#print axioms combineBlock
end
end Short2755.Primary.RootGame.Alias29.Reentry
