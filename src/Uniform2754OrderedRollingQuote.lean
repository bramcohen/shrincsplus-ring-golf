import Uniform2754OrderedScreen
import Uniform2754HighLoadCarrierAccept
import Uniform2754ChainScalarProofCenters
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling


open Colors CarrierPaid CarrierRolled CarrierAccept

def rolledCost (L : ℕ → Rolling.Step) (s : ℕ)
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) :=
  CensusSum.run n (CensusSum.screen accept ρ) (CensusSum.scaled (rolled L s))

theorem quoteRolled (L : ℕ → Rolling.Step) (h4 : s%4=0) (hs : s<36)
    (hq : n ≤ q) (vr : Wave.valid q f)
    (admitRows : ∀ d∈datesFrom s,Colors.accepts (n:=n) g q f d M (L d))
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) (nn : ∀ i l,0 ≤ ρ i l)
    {R : ℚ} (cost : rolledCost L s accept ρ ≤ R) : Quoted s accept ρ R := by
  have dates := calendarFrom h4 hs.le
  have valid := rolledGood L
  refine ⟨datesFrom s,g,q,f,M,table8,rescale (rolled L),CensusSum.starts accept,
    dates,nn,fun _ => mul_nonneg (Nat.cast_nonneg _) (valid _ _),
    fun t => finalPrice t table8 (rolled L) (fun k h _ => rolledPay L k h),
    byStep dates valid admitRows (rolledSteps L h4 hs.le),CensusSum.starts_iff accept,
    hq,vr,fun _ => _root_.Uniform2754.ChainScalarProof.table8_nonnegative _ _,
    fun _ => le_rfl,hs,?_⟩
  rw [CensusSum.startCost]
  exact cost

theorem quoteSupply (Φ : ℕ → CarrierAccept.Supply) (h4 : s%4=0) (hs : s<36)
    (hq : n ≤ q) (vr : Wave.valid q f)
    (supply : ∀ d∈datesFrom s,Supplies (n:=n) g q f d M (Φ d))
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) (nn : ∀ i l,0 ≤ ρ i l) :
    Quoted s accept ρ (rolledCost (fun d => (Φ d).step d) s accept ρ) :=
  quoteRolled (fun d => (Φ d).step d) h4 hs hq vr
    (fun d hd => acceptsOf (supply d hd) (stepCovers _ _)) accept ρ nn le_rfl
#print axioms quoteSupply
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
