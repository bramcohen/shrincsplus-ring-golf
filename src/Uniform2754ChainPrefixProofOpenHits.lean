import Uniform2754ChainPrefixProofOpenEnvelope
import Uniform2754ChainRepairMarkPool
import Uniform2754HighSourceMixed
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
def anyHit (k : Fin 3) (y : Ticket) := ∃ z ∈ S, matched f k t g z y

theorem cappedHit (a : Fin n) (v : ℚ)
    (test : ∀ z ∈ S, rateTest f k t g H a z v) :
    probability (fun y => H a y ∧ anyHit f t g S k y) ≤
      probability (H a) * min 1 (S.card*v) := by
  rw [mul_min_of_nonneg _ _ (probNN _)]
  refine le_min ?_ ?_
  · rw [mul_one]
    exact probMono fun _ h => h.1
  refine le_trans (bucketUnion _ S
    (fun z y => H a y ∧ matched f k t g z y) (fun _ => probability (H a)*v)
    (by rintro y ⟨h,z,hz,e⟩;exact ⟨z,hz,h,e⟩) test) ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]

theorem freshPositions (U F : Finset (Fin n)) (V : Finset Spot) (dis : Disjoint F U)
    (test : ∀ i∈F, ∀ z∈V, rateTest f k t g H i z (1/2048)) :
    let G := includeHits H (fun _ => anyHit f t g S k) U
    probability (fun b => history G b ∧ restricted f (Event.tapes k b) t g F V) ≤
      probability (history G) * freshCount F.card V.card := by
  intro G
  let R := fun (i : Fin n) (_ : Spot) => if i∈F then (1/2048:ℚ) else 1
  have paid (i : Fin n) (z : Spot) (hz : z∈V) : rateTest f k t g G i z (R i z) := by
    by_cases hi : i ∈ F
    · have e : G i=H i := unchanged (disjoint_left.mp dis hi)
      unfold rateTest
      rw [e,show R i z = 1/2048 by simp [R,hi]]
      exact test i hi z hz
    unfold rateTest
    rw [show R i z=1 by simp [R,hi],mul_one]
    exact probMono fun y h => h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fresh R V (T:=F) (by intro i hi z _;simp [R,hi])) (probNN _))
  unfold all
  rw [mul_sum]
  refine bucketUnion _ _ (fun a => history (held k f t g G (schedule a))) _ ?_
    (fun a _ => charges f k t g G R a paid)
  rintro b ⟨h,a,m⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,fun z => (m z).1⟩,?_⟩
  intro i
  refine ⟨h i,?_⟩
  intro z hz
  obtain ⟨u,rfl,rfl⟩ := (scheduleIff a i z).mp hz
  exact (m u).2
#print axioms freshPositions
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
