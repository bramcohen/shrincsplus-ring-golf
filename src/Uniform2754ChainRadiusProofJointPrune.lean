import Uniform2754ChainRadiusProofTenInvoice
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

theorem mutedRelease {p : Paired.Pick (Fin n)} {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a)) (ey : r=Paired.picked y)
    (hp : p = pickBand g r) :
    (mutedSet r).card + Paired.stays r + (freeLabels g p).card ≤ n := by
  rw [(freeAny y ey hp).1]
  apply le_trans _ (show (univ : Finset (Fin n)).card ≤ n by simp)
  have eq : sharedSet r (univ \ Cohorts.live T) = univ.filter fun j => r j = .plain .dark := by
    ext j
    rw [plainDark y ey,mem_filter]
    simp
  rw [eq]
  simp only [mutedSet,Paired.stays,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  cases r j with
  | plain a =>
    cases a <;> simp [Choice.shape,Choice.run] <;> split <;> omega
  | muted k o b =>
    simp [Choice.shape,Choice.run,Run.atSlot]
    split <;> simp [Event.live]

theorem sameSuffix {m' : Mask} (eq : requestsAt m d = requestsAt m' d)
    (n u : ℕ) (freq : Code → ℕ) (s μ : ℕ) :
    histTotal n u d m freq s μ = histTotal n u d m' freq s μ := by
  unfold requestsAt at eq
  have h (ctx : Context) (q z lim : ℕ) (deb : Fin 4 → ℕ) (v : Mask) (s : Selection) (shift : Bool) :
      PackedRow.oneMask ctx q z lim deb d m v s shift =
      PackedRow.oneMask ctx q z lim deb d m' v s shift := by
    funext ns
    simp only [PackedRow.oneMask,eq]
  simp only [histTotal,Cell.bill,PackedRow.run,h]

#print axioms sameSuffix
#print axioms mutedRelease
def tightQuote (n u : ℕ) (d : Fin 4) (freq : Code → ℕ) (incoming : Bool) (c : ℕ) : Stack :=
  fun m _ s =>
    let f := (Partial.due incoming d m).card
    let b := mass freq (fun _ => 1)
    if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
      max 0 ((range (min f (n-s-b-f)+1)).sup' (by simp) (fun j => histTotal n u d m freq s (f+j)))
    else 0

variable {incoming first : Bool} {w : Window} {p : Paired.Pick (Fin n)}
open Paired.Duty
theorem tightReceipt (dom : Paired.History2754Arrival.domain 7 g) :
    RadiusChecks i d g p incoming first (tightQuote n (Event.width i) d
        (pickFrequency d g p) incoming (Paired.load p false+Paired.load p true)) := by
  intro m hm
  constructor
  · intro t s
    unfold tightQuote
    dsimp only
    split
    · exact le_max_left ..
    exact le_rfl
  intro x l a y hp low V
  unfold V
  have h := freeAny y rfl hp
  let r0 := Paired.picked y
  let t := afterwards 7 g defer r0
  have small : Paired.stays r0 + (freeLabels g p).card ≤ n := by
    rw [←h.2,h.1]
    have sub : (sharedSet r0 (univ \ Cohorts.live t)).card ≤ (univ \ Cohorts.live t).card :=
      card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at sub
    have low : (Cohorts.live t).card ≤ n := by simpa using card_le_univ (Cohorts.live t)
    exact (Nat.add_le_add_left sub _).trans (Nat.add_sub_of_le low).le
  have cap := mutedRelease y rfl hp
  have mi := muteMin y
  have ma := muteCap y
  have k : Paired.stays (Paired.picked y) + (freeLabels g p).card + l.card ≤ n := by omega
  have eq : Paired.load p false + Paired.load p true = Paired.History2754Arrival.count g r0 :=
    by rw [hp];exact pickedCount ..
  rw [compTotalEq dom y rfl hp,←histTotalEq dom]
  unfold tightQuote
  dsimp only
  have sz := sizeEq (p:=p) dom d
  rw [eq,if_pos ⟨by change Paired.stays (Paired.picked y) + mass (pickFrequency d g p) (fun _ => 1) + l.card ≤ n; omega,obligated y,low⟩]
  apply le_trans _ (le_max_right ..)
  let j := (mutedSet (Paired.picked y)).card - l.card
  have mem : j ∈ range (min l.card (n-Paired.stays (Paired.picked y)-mass (pickFrequency d g p) (fun _ => 1)-l.card)+1) := mem_range.mpr (by unfold j;omega)
  have e : l.card+j = (mutedSet (Paired.picked y)).card := Nat.add_sub_of_le mi
  conv_lhs => rw [←e]
  exact le_sup' (fun k => histTotal _ _ _ _ _ _ (l.card+k)) mem

theorem tightPanel [Fact _root_.Uniform2754.WarmReplay] {incoming first : Bool} (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first
        (tightQuote n (Event.width i) d (pickFrequency d g p) incoming
          (Paired.load p false+Paired.load p true)) :=
  radiusStackBound lim h hp (tightReceipt h.fit.ready)

#print axioms tightPanel

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
