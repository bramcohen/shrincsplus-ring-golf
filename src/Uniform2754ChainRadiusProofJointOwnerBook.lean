import Uniform2754ChainRadiusProofJointOwnerFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
open Bands.Cohorts.ChainRim
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

abbrev TariffBook := Fin 3 → ℕ → Fin 4 → Bool → Bool → Mask → ℕ → Tariffs

def TariffBookPaid (R : ℕ) (B : TariffBook) :=
  ∀ i n d incoming first, 3 ≤ n → n ≤ 28 →
  ∀ m ∈ Paired.Duty.selected d incoming first, ∀ s μ,
    let f := (Partial.due incoming d m).card
    f ≤ μ → μ ≤ 2*f → s+μ ≤ n →
      TariffCheck n (Event.width i) d m s μ R (B i n d incoming first m μ)

def selectPrice (n b c f s : ℕ) (X : ℕ → ℚ) : ℚ :=
  if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
    (range (min f (n-s-b-f)+1)).sup' (by simp) (fun j => X (f+j))
  else 0

theorem selectPositive (n b c f s : ℕ) (X : ℕ → ℚ) (h : ∀ j, 0 ≤ X j) :
    0 ≤ selectPrice n b c f s X := by
  unfold selectPrice
  split
  · exact (h (f+0)).trans (Finset.le_sup' (fun j => X (f+j)) (mem_range.mpr (by omega)))
  exact le_rfl

theorem selectPaid (n b c f s μ : ℕ) (X : ℕ → ℚ)
    (h : s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 ∧ f ≤ μ ∧ μ ≤ 2*f ∧ μ+s+b ≤ n) :
    X μ ≤ selectPrice n b c f s X := by
  rw [selectPrice,if_pos ⟨h.1,h.2.1,h.2.2.1⟩]
  have bnd : μ-f ∈ range (min f (n-s-b-f)+1) := mem_range.mpr (by omega)
  have win := Finset.le_sup' (fun j => X (f+j)) bnd
  simpa only [Nat.add_sub_of_le (show f ≤ μ by omega)] using win

def bookQuote (R : ℕ) (B : TariffBook) (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (c : ℕ) (freq : Code → ℕ) : Stack :=
  fun m _ s =>
    let f := (Partial.due incoming d m).card
    let b := mass freq (fun _ => 1)
    selectPrice n b c f s (fun μ => tariffPrice freq s R (B i n d incoming first m μ))

theorem liftTariff {w : Window} {E L : ℕ} {freq : Code → ℕ} (P : Possible n d w E L freq)
    (ed : LatePair.decode (n-w.k-E-L) w.x (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (hi : n ≤ 28) (s R : ℕ) (F : Tariffs) :
    tariffPrice freq s R F ≤ tariffPrice (upperProfile n d w E L (flags freq)) s R F := by
  obtain ⟨eb,ea⟩ := envelopeSizes P ed
  simp only [tariffPrice,eb,ea]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have hn : mass freq (fun _ => 1) ≤ 28 := by have := P.count;omega
  apply liftOwner _ _ _ _ _ hn (eb.le.trans hn) (liftPossible P ed)
  · exact (congrArg hotGroups ed).symm.trans rfl
  exact (congrArg quietGroups ed).symm.trans rfl

theorem bookOK {R : ℕ} {B : TariffBook} (paid : TariffBookPaid R B) {w : Window} {E L : ℕ}
    {freq : Code → ℕ} (ok : Possible n d w E L freq)
    (ed : LatePair.decode (n-w.k-E-L) w.x (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (lo : 3 ≤ n) (hi : n ≤ 28) (i : Fin 3) (incoming first : Bool) :
    ValidCell n (Event.width i) d incoming first (E+L) freq
      (bookQuote R B i n d incoming first (E+L) (upperProfile n d w E L (flags freq))) := by
  intro m hm t s
  let f := (Partial.due incoming d m).card
  let g := upperProfile n d w E L (flags freq)
  let b := mass g (fun _ => 1)
  have eb : b = mass freq (fun _ => 1) := (envelopeSizes ok ed).1
  let X := fun μ => tariffPrice g s R (B i n d incoming first m μ)
  constructor
  · exact selectPositive n b (E+L) f s X (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro μ hμ
  have h := hμ
  unfold offeredAt at h
  dsimp only at h
  have lim : s+mass freq (fun _ => 1)+μ ≤ n := by omega
  have pay := paid i n d incoming first lo hi m hm s μ (by omega) (by omega) (by omega)
  have one : histTotal n (Event.width i) d m freq s μ ≤ X μ :=
    (tariffHist ok hi lim pay).trans (liftTariff ok ed hi _ _ _)
  exact one.trans (selectPaid n b (E+L) f s μ X (by rw [eb]; exact hμ))
#print axioms bookOK
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
