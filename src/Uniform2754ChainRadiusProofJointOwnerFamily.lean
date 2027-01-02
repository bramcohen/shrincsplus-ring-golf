import Uniform2754ChainRadiusProofJointOwnerProfileCore
import Uniform2754ChainRadiusProofJointHotPaid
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

abbrev Tariffs := ℕ → ℕ → ℕ → OwnerFee

def TariffCheck (n u : ℕ) (d : Fin 4) (m : Mask) (s μ R : ℕ) (F : Tariffs) :=
  ∀ b, s+b+μ ≤ n → ∀ A ≤ b, ∀ p ≤ b, ∀ t ≤ p, ∀ bit, ∀ D ≤ b-p, ∀ k ≤ D,
    t+k ≤ A → A+(p-t)+(D-k) ≤ b →
    sharedTable n u d m s μ b A (tableDefault n d m s μ b A) p t bit D k ≤
      (F b s A p t bit D k : ℚ)/R

def FirstCheck (n : ℕ) (d : Fin 4) (m : Mask) (s R : ℕ) (F : Tariffs) :=
  ∀ b, s+b ≤ n → ∀ A ≤ b, ∀ p ≤ b, ∀ t ≤ p, ∀ bit, ∀ D ≤ b-p, ∀ k ≤ D,
    t+k ≤ A → A+(p-t)+(D-k) ≤ b →
    numericTable (2^500) n d m s b A p t bit D k ≤ (F b s A p t bit D k : ℚ)/R

theorem firstCheckPaid {u s R : ℕ} {F : Tariffs} (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : m ∈ Bands.first d) (pay : FirstCheck n d m s R F) : TariffCheck n u d m s 0 R F := by
  intro b lim A ha p hp t ht bit D hd k hk hot cold
  exact (oneDirect (n:=n) (d:=d) (u:=u) (m:=m) (b:=b) (s:=s) (p:=p) (t:=t)
    (bit:=bit) (D:=D) (k:=k) lo hi hl lim ha hp ht hd _).trans
      (pay b lim A ha p hp t ht bit D hd k hk hot cold)

def tariffPrice (freq : Code → ℕ) (s R : ℕ) (F : Tariffs) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  (ownerPrice b A freq (F b s A) : ℚ)/R

theorem tariffHist {w : Window} {E L u s μ R : ℕ} {freq : Code → ℕ} {F : Tariffs}
    (ok : Possible n d w E L freq) (hi : n ≤ 28)
    (lim : s+mass freq (fun _ => 1)+μ ≤ n) (pay : TariffCheck n u d m s μ R F) :
    histTotal n u d m freq s μ ≤ tariffPrice freq s R F := by
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  have ha : A ≤ b := by
    have h : A = tierSize freq 1 := by simp [A,mass,tierSize,ten,tier]
    have := sizes freq
    omega
  let Y : ℕ → ℕ → Channel := fun p t bit D k => (F b s A p t bit D k : ℚ)/R
  have bound := ownerPriceBound b A freq (F b s A) R Y (fun _ _ _ _ _ => rfl)
  have eb : mass freq (fun _ => 1)=b := rfl
  rw [shareTable ok hi u m s μ b A eb rfl (by omega) (tableDefault n d m s μ b A)]
  exact (reachableLookup (A:=A) freq (by omega) eb rfl (pay b lim A ha)).trans
    ((le_max_right _ _).trans bound)
#print axioms tariffHist
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
