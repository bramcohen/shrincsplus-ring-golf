import Uniform2754OrderedRecentHot
import Uniform2754OrderedDormantDue
import Uniform2754OrderedAppointment
import Uniform2754OrderedGranted
import Uniform2754OrderedOrdinarySeed
import Uniform2754OrderedCenterSeed
import Uniform2754OrderedGuardedSweep
import Uniform2754OrderedCountGuarded
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}

variable {cut d : ℕ}

variable {fee : ℕ → ℚ} {l : Lane} {k' : Fin n} {y : List (Record (Fin n))}
    {vs : List Visit} {a' : Seed}

variable {C : Account}

/-- These conditions concern one physical population before restriction by a history. -/
inductive allowance (w : Contacts.Path) (D : Finset Seed) (s : ℕ) (hot : Bool)
    (charge : Lane → ℚ) (G d : ℕ) : Prop where
  | ordinary (C : Account) (entry : ready w s D C) (initial : C.hot=hot)
      (high : ∀ l, reserve D.card C s l ≤ charge l)
  | recent (lag date rad : ℕ) (P : ℚ) (entry : Recent w D s lag date rad P)
      (first : 1 ≤ s)
      (high : ∀ l,(if l=.none then (D.card:ℚ) else P*releaseRate lag s date rad) ≤ charge l)
  | liveNow (base : ∀ x∈D,(play x).site s=w.site s) (center : hot=true)
      (high : 2^46 ≤ charge .centered)
  | free (unused : (D.card:ℚ) ≤ charge .none) (used : ∀ l,l≠.none → 2^46 ≤ charge l)
  | marked (i j δ cut : ℕ) (P cap : ℚ)
      (site : appointment w D i j δ cut P) (cold : hot=false)
      (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
      (exceptionDate : cut=0 ∨ (cut=s+d ∧ d<G ∧ s+d<36))
      (mass : (D.card:ℚ) ≤ cap)
      (high : ∀ l, firstFee cap (fun L => feeAt P δ L j) i s l ≤ charge l)

variable {G : ℕ} {H : Fin n → Bool} {ρ : Fin n → Lane → ℚ} {j' : Tagged n}

theorem allowance.pay (h : B≤44) (dates : calendar s bs) (before : s<36)
    (ok : admittedForm bs g q f M H j')
    (actual : witness B t s g q f M j'.1.all j'.1.live (symbols v) S c bs j'.2)
    (run : ∀ x∈S k', prefixRun (play x) (goal B t) s G d)
    (start : ∀ x∈S k', (play x).site s=(goal B t).site s)
    (k : Fin n)
    (bill : allowance (goal B t) (S k) s (H k) (ρ k) G d) :
    due ρ g bs j' (goal B t) (restricted B g bs S j' t) k := by
  have one := exampleSeed h dates actual k
  cases bill with
  | ordinary C entry initial high => exact ordinarySeed dates before ok one entry initial high
  | recent lag date rad P entry first high => exact entry.pay first dates before ok one high
  | liveNow base center high => exact centerSeed dates ok one base center high
  | free unused used => exact unpinned dates before ok one unused used
  | marked i j δ cut P cap site cold lo hi first lag exceptionDate mass high =>
    have sub : restricted B g bs S j' t k ⊆ S k := filter_subset _ _
    refine (site.honor sub lo hi).dueAt first lag before dates ok one cold ?_
      ((Nat.cast_le.mpr (card_le_card sub)).trans mass) high
    rcases exceptionDate with rfl|⟨rfl,stop,small⟩
    · exact skipped.zero dates (by omega)
    obtain ⟨b,x,hx,sel,_⟩ := actual
    have m := Fintype.mem_piFinset.mp hx k'
    exact grantedFromSeed (i:=k') h stop small (run _ m) (start _ m) sel
#print axioms allowance.pay
end

section
variable {τ : Tape}
theorem carrierSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (i : Fin n) (G : ℕ) (D : Finset (Teams n))
    (h : B ≤ 44) (hg : G ≤ 8) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (τ : ℕ → Tape) (U : ℕ → Fin n → Finset Seed) (ok : ∀ d i,stable (U d i))
    (C : Tape → Fin n → Account) (hot : ∀ t i,(C t i).hot=H i)
    (before : s<36) (center : H i=true)
    (run : ∀ d ≤ G, ∀ x∈U d i, prefixRun (play x) (goal B (τ d)) s G d)
    (base : ∀ d ≤ G, ∀ x∈U d i, (play x).site s = (goal B (τ d)).site s)
    (credit : ∀ d ≤ G, 2^46 ≤ ρ i .centered * 2^min G (d+1))
    (fees : ∀ d ≤ G, ∀ k, k≠i → allowance (goal B (τ d)) (U d k) s (H k) (ρ k) G d) :
    (∑ d ∈ range (G+1), guardedMean (τ d) (U d) (allEvent D s B q f bs H) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine guardedSweep dates ρ good low atEnd localFees A start i G (36-s) D h hg hq vr
    nn cap τ U ok C hot ?_
  intro d hd j v form actual
  refine billFromRun dates before (exampleSeed h dates actual i) (run d hd) ?_
  intro k
  by_cases eq : k=i
  · subst k
    apply centerSeed dates form (exampleSeed h dates actual i) (base d hd) center
    simpa only [creditOne,if_true] using credit d hd
  refine allowance.pay (k':=i) h dates before form actual (run d hd) (base d hd) k ?_
  have e : creditOne i (min G (d+1)) ρ k = ρ k := by
    funext l
    simp [creditOne,eq]
  rw [e]
  exact fees d hd k eq
#print axioms carrierSweep
end

section
variable {τ : Tape}
theorem countCarrier {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (i : Fin n) (G : ℕ) (D : Finset (Teams n))
    (h : B ≤ 44) (hg : G ≤ 8) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (τ : ℕ → Tape) (U : ℕ → Fin n → Finset Seed) (ok : ∀ d i,stable (U d i))
    (C : Tape → Fin n → Account) (hot : ∀ t i,(C t i).hot=H i)
    (before : s<36) (center : H i=true)
    (run : ∀ d ≤ G, ∀ x∈U d i, prefixRun (play x) (goal B (τ d)) s G d)
    (base : ∀ d ≤ G, ∀ x∈U d i, (play x).site s = (goal B (τ d)).site s)
    (credit : 2^46 ≤ ρ i .centered)
    (fees : ∀ d ≤ G, ∀ k, k≠i → allowance (goal B (τ d)) (U d k) s (H k) (ρ k) G d) :
    (∑ d ∈ range (G+1), guardedMean (τ d) (U d) (allEvent D s B q f bs H)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine countGuarded dates ρ good low atEnd localFees A start i G (36-s) D h hg hq vr
    nn cap τ U ok C hot ?_
  intro d hd j v form actual
  refine fromRun dates before (exampleSeed h dates actual i) (run d hd) ?_
  intro k
  by_cases eq : k=i
  · subst k
    exact centerSeed dates form (exampleSeed h dates actual i) (base d hd) center credit
  exact allowance.pay (k':=i) h dates before form actual (run d hd) (base d hd) k (fees d hd k eq)
#print axioms countCarrier
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
