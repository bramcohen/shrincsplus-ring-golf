import Uniform2754CompletePinBound
import Uniform2754CompleteFrontBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Density
open Coins.Account Coins.Account.CarrierTapePaid
variable {s n B : ℕ} {S : Finset Seed} {M : ℚ}

/-- The same upper count pays a centered lane and the first subsequent
activation of a fresh lane. It need only hold separately at each site. -/
def pointwise (s : ℕ) (S : Finset Seed) (M : ℚ) :=
  ∀ y : Site, Sparse play blank (S.filter fun x => (play x).site s = y) s M

theorem pointPin {t : ℕ} (hs : s ≤ 36) (ht : t ≤ s)
    (old : Sparse play blank S t M) {x : Site} (pos : ∀ a ∈ S,(play a).site t = x) :
    pointwise s S (M * Reentry.Partial.siteRate (s-t)) :=
  fun _ => Reentry.Partial.pin old (filter_subset _ _) ht (by omega)
    (fun a ha => pos a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)

theorem pointFree (hs : s ≤ 36) (S : Finset Seed) : pointwise s S (2^46) := by
  intro y
  exact freeSource (by omega) fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

def poolAt (B s : ℕ) (U : Finset Seed) (t : Tape) (h : Bool) :=
  U ∩ sitePool B s t h

variable {J : Type} {U : J → Tape → Fin n → Finset Seed}
  {P : J → Tape → Fin n → ℚ}

structure Profile (s : ℕ) (U : J → Tape → Fin n → Finset Seed) (P : J → Tape → Fin n → ℚ) : Prop where
  ok : ∀ i t l, Coins.stable (U i t l)
  inv : ∀ i (b : Bonus n) t, U i (Coins.shift b t) = U i t
  pay : ∀ i t l, pointwise s (U i t l) (P i t l)

theorem Profile.accounts (h : Profile s U P) (hs : s ≤ 36) (hB : B ≤ 26) (H : J → Fin n → Bool) :
    Accounts' n s B (fun i t l => poolAt B s (U i t l) t (H i l)) H
      (fun i t l => siteAccount B s (P i t l) (H i l)) where
  ok := by
    intro i t l x hx b
    obtain ⟨a,c⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨h.ok i t l x a b,sitePool_stable B (by omega : s ≤ 44) t (H i l) x c b⟩
  inv := by
    intro i b t
    funext l
    rw [poolAt,poolAt,h.inv i b t,sitePool_inv B (by omega) (by omega : s ≤ 44)]
  hot := fun _ _ _ => siteAccount_hot ..
  initial := by
    intro i t l V sub
    cases e : H i l with
    | false => simp only [siteAccount];trivial
    | true =>
      rw [e] at sub
      have m (x : Seed) (hx : x ∈ V) := mem_inter.mp (sub hx)
      have same (x : Seed) (hx : x ∈ V) : (play x).site s = (goal B t).site s :=
        (CarrierTapePaid.live_iff (play x) (goal B t) s).mp (mem_sitePool.mp (m x hx).2)
      simp only [siteAccount, if_true]
      exact ⟨sparseMono play (h.pay i t l ((goal B t).site s))
        (fun x hx => mem_filter.mpr ⟨(m x hx).1,same x hx⟩) le_rfl,same⟩

theorem Profile.limits (h : Profile s U P) (hs : s ≤ 36) (B : ℕ) (H : J → Fin n → Bool)
    (i : J) (t : Tape) :
    Limits s (fun l => poolAt B s (U i t l) t (H i l))
      (fun l => siteAccount B s (P i t l) (H i l)) (fun l => P i t l / 2^46) where
  nn := fun l => div_nonneg (sparseNonneg play (h.pay i t l (siteAt 0))) (by positivity)
  bound := by
    intro l _ z
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (atSiteBound hs (h.ok i t l) (h.pay i t l) z)
    exact fun x hx => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

#print axioms Profile.accounts
#print axioms Profile.limits
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
