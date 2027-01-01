import Uniform2752LargeFirstTrialWeight
import Uniform2752RetainedPrefixGroup

/-! Physical records for one choice of the large list, ordinary
picks and ordered small markers. The ordinary footprint may identify
positions, so assign labels to its union, not to the individual picks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]

abbrev Draws (k : Fin 3) (q : ℕ) := Fin q → Tape45 (Event.width k)
abbrev TrialRow (k : Fin 3) (q h : ℕ) (L Y : Type) :=
  Draws k q × L × (Fin h → Fin q) × Y

variable (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

def fixedTests (v : Draws k q) : Prop :=
  centerSet (Event.owner k r) (fun l => (v l).1) = S ∧
    tapeCounts (bundle45 k v) (Event.path k r) t ∧
    ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ)

def trials : Finset (TrialRow k q h L Y) :=
  Retained.Prefix.outer names (fun v g => positioned (relSites k (r,v)) 0 g δ) live

def hitPick (A : Finset (ℕ × ℕ)) (v : Draws k q) (f : A → Fin q) : Prop :=
  fixedTests k j t S r M v ∧
    ∀ u : A, ((bundle45 k v).pos (f u) u.val.1).val = u.val.2

theorem footprint_hits (xs : List Arc) (v : Draws k q) :
    footprintFee k j xs t r M S K T v =
    let w := Event.path k r
    let U := routeDates w j M xs
    ∑ m ∈ plans w U j T, pickCost U K T m *
      ∑ f ∈ legalLabels q (footprint w U m),
        if hitPick k j t S r M (footprint w U m) v f then (1:ℚ) else 0 := by
  by_cases test : fixedTests k j t S r M v
  · unfold footprintFee
    dsimp only
    have ok := test
    unfold fixedTests at ok
    rw [if_pos ok]
    refine sum_congr rfl fun m _ => congrArg (_ * ·) (sum_congr rfl fun f _ => ?_)
    unfold assigned
    refine marker_ite _ _ ?_
    exact (and_iff_right test).symm
  have no (A : Finset (ℕ × ℕ)) (f : A → Fin q) : ¬ hitPick k j t S r M A v f :=
    fun ok => test ok.1
  unfold footprintFee
  dsimp only
  unfold fixedTests at test
  rw [if_neg test]
  simp only [no,if_false,sum_const_zero,mul_zero]

def hitMarker (xs : List Arc) (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker)
    (v : Draws k q) (l : L) (e : Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q) : Prop :=
  let ys := List.ofFn a
  let b := BoundaryFrame.frame (Event.path k r) j
  (∀ i, b.marker (bundle45 k v) (j+1) (Contacts.Sieve.Small.age xs ys i)
      (Contacts.Sieve.Small.coordX xs ys i) (e i)) ∧
    ∀ i, keep l xs i (e (.inl i))

def jointRecords (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker) :=
  let U := routeDates (Event.path k r) j M xs
  let A := fun d => footprint (Event.path k r) U d
  Retained.Prefix.pairs (trials k δ r names live) (fun d => legalLabels q (A d))
    (fun b : Fin (P.len xs) → Contacts.Sieve.Small.Marker =>
      (univ : Finset (Contacts.Sieve.Small.Pick xs (List.ofFn b) ↪ Fin q)))
    (fun d row f => hitPick k j t S r M (A d) row.1 f)
    (fun b row e => hitMarker P k j r keep xs b row.1 row.2.1 e) m a

theorem joint_count (xs : List Arc) :
    (∑ row ∈ trials k δ r names live,
      footprintFee k j xs t r M S K T row.1 *
        markerTrials (BoundaryFrame.frame (Event.path k r) j) (bundle45 k row.1)
          (j+1) xs (P.len xs) (P.need xs) (keep row.2.1 xs)) =
    let U := routeDates (Event.path k r) j M xs
    ∑ m ∈ plans (Event.path k r) U j T,
      ∑ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        pickCost U K T m * listFee (gaps xs.toFinset) (P.need xs) a *
          ((jointRecords P k j t S δ r M names live keep xs m a).card : ℚ) := by
  let U := routeDates (Event.path k r) j M xs
  let A := fun d => footprint (Event.path k r) U d
  refine Eq.trans ?_ (Retained.Prefix.pair_count (trials k δ r names live)
    (plans (Event.path k r) U j T) (Contacts.Sieve.Small.supported (P.len xs) univ)
    (fun d => legalLabels q (A d))
    (fun b => (univ : Finset (Contacts.Sieve.Small.Pick xs (List.ofFn b) ↪ Fin q)))
    (fun d row f => hitPick k j t S r M (A d) row.1 f)
    (fun b row e => hitMarker P k j r keep xs b row.1 row.2.1 e)
    (pickCost U K T) (listFee (gaps xs.toFinset) (P.need xs)))
  refine sum_congr rfl fun row _ => congrArg₂ (· * ·) (footprint_hits _ _ _ _ _ _ _ _ _ _) ?_
  unfold markerTrials
  refine sum_congr rfl fun a _ => congrArg (_ * ·) (sum_congr rfl fun e _ => ?_)
  exact marker_ite _ _ Iff.rfl

#print axioms footprint_hits
#print axioms joint_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
