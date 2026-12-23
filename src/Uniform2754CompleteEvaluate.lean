import Uniform2754CompleteDensityAnchor
import Uniform2754ChainRepairPhysicalEvaluate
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

variable {d : Fin n → ℚ}
open Coins.Density

theorem totalNN (nn : ∀ i, 0 ≤ d i) (good : ∀ i,sound (c i)) (z : Lanes n) :
    0 ≤ Density.total (fun i => (S i).card) c s d z := by
  rw [← expandTotal]
  exact mul_nonneg (prod_nonneg fun i _ => nn i)
    (prod_nonneg fun i _ => solvent (good i) _ _ _)

theorem reducedNN {E : ℕ → ℕ → ℚ} (nn : ∀ i, 0 ≤ d i)
    (pos : 0 ≤ E K.card (T.card-K.card)) (good : ∀ i,sound (c i)) :
    0 ≤ reduced d S c s g bs T K E u := by
  unfold reduced Density.bill
  dsimp only
  split
  · exact mul_nonneg (mul_nonneg (totalNN nn good _)
      (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

def startFee (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account)
    (s : ℕ) (a : Lanes n) := Density.total (fun i => (S i).card) c s d a

def reducedTag (d : Fin n → ℚ) (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ)
    (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * reduced d S c s g bs j.1.all j.1.live E j.2) * markedRate bs j.2

theorem reducedTagEq {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    reducedTag d S c s g bs E j = startFee d S c s (taggedStart g bs j) *
      (chainCost g bs (taggedRoute g bs j) * j.1.cost E) := by
  have sub : j.1.live⊆j.1.all := j.1.property
  unfold reducedTag reduced Density.bill Archive.rate taggedRoute Archive.route
  rw [if_pos sub,routeCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  unfold startFee Density.total taggedStart Archive.initial Teams.cost
  ring

theorem evaluateReduced (nn : ∀ i, 0 ≤ d i) {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (good : ∀ i,sound (c i))
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,reducedTag d S c s g bs E j ≤ ∑ a∈A,startFee d S c s a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (totalNN nn good a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [reducedTagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

#print axioms evaluateReduced
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
