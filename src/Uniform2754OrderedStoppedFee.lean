import Uniform2754OrderedStoppedBatch
import Uniform2754OrderedMixture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native


open Reentry.Uniform2754.HighSource.Return.OrbitBill
namespace Stopping
open Eighth
open Close

open Reentry.Uniform2754.HighSource.LateCount.Full (Population)
variable {m : Fin 9}

theorem original (k : Fin 3) (y : Ticket) : SamePast k 35 (clearTail y) y := by
  have q : SamePast k 35 y (clearTail y) := pastWide _ (by decide)
  exact ⟨q.owner.symm,q.turns.symm,fun i hi => (q.sites i hi).symm⟩

def discount (v : Population k n 35 x) (m : Fin 9) :=
  ∑ L ∈ batches (p:=35) v m, quoteMass (p:=35) v L / 2^(depthOf L)

theorem mean (s : Ranks (Fin n)) (z : Core k) (A : Fin n → Finset (Core k)) (ord : ordered 35 m)
    (V : ∀ y : Ticket, Paired.Forest.Prefix 36 (routeOf k z) (Event.path k y) → Population k n 35 y)
    (same : ∀ y h, (V y h).H = onCore k ∘ A) (q : ℚ)
    (cap : ∀ y h, discount (V y h) m ≤ q) :
    avg (fun r => avg (pinnedFee 35 m s A (Close.anchor 35 9 z s.2 r))) ≤
      probability (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) * q := by
  let a := Close.anchor 35 9 z s.2
  let pre := fun y => Paired.Forest.Prefix 36 (routeOf k z) (Event.path k y)
  let S := fun y => if h : pre y then batches (p:=35) (V y h) m else ∅
  let F := fun y (L : List (Cover.Mark (Fin n))) (u : Ticket) =>
    if h : pre y then finalBatch (populationBatch (V y h) L) k u else 0
  have good (r : Ticket) : pre (clearTail (a r)) := by
    unfold clearTail a
    rw [←Close.anchorRepaint (j:=35) (d:=8) (hi:=by decide)]
    exact activePrefix (z:=z) 35 (by decide) (draw k _).1 9 s.2 _
  have lim (r : Ticket) : ∀ L ∈ S (clearTail (a r)), depthOf L ≤ 8 := by
    simp only [S,dif_pos (good r)]
    exact fun L hl => (bounded _ hl ord).1
  let C := (Fintype.card (Bucket n) : ℚ)
  have cn : 0 ≤ C := Nat.cast_nonneg _
  refine le_trans (b:=avg fun r => (∑ L ∈ S (clearTail (a r)), F (clearTail (a r)) L (a r))/C) ?_ ?_
  · apply avgMono
    intro r
    simp only [F,S,dif_pos (good r)]
    refine div_le_div_of_nonneg_right (bindEight (p:=35) (m:=m) (original k (a r))
      ?_ _ (same _ (good r)) 9 s _ ?_) cn
    · unfold clearTail Event.digits
      rw [Wide.ranks]
    intro b
    rw [same]
    exact le_rfl
  have avg_div (f : Ticket → ℚ) : avg (fun r => f r/C) = avg f/C := by
    unfold avg
    rw [←sum_div,div_right_comm]
  rw [avg_div,mixture 9 s.2 z S F depthOf lim,←avg_div]
  refine le_trans (b:=avg fun _ : Ticket =>
    probability (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) * q) ?_ (avgConst _).le
  apply avgMono
  intro r
  change (∑ L ∈ S (clearTail (a r)), stopAt (depthOf L) (F (clearTail (a r)) L) (a r))/C ≤ _
  simp only [S,F,dif_pos (good r)]
  rw [←same _ (good r)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap _ (good r)) (nonnegAvg _))
  rw [discount,mul_sum,sum_div]
  exact sum_le_sum fun L hl => (bounded _ hl ord).2 _ (original k (a r))

variable {A : Fin n → Finset (Core k)} {z : Core k}
theorem physicalPaid (ord : ordered 35 m) (s : Ranks (Fin n))
    {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
    (packet : LivePacket k A (routeOf k z) 35 M g d inner) (sub : ∀ a,T a⊆A a)
    {q : ℚ} (nn : 0 ≤ q)
    (bound : ∀ x : Ticket, ∀ pre : Paired.Forest.Prefix (35+1) (routeOf k z) (Event.path k x),
        discount (packet.population (by decide : 35<44) pre) m ≤
        (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q) :
    ∑ a∈Fintype.piFinset T,fixedCell 35 9 z s (completeClass 35 (span 35) (span_le 35) m) a ≤ (∏ a,M a)*q := by
  refine coveredBill (b:=9) packet s (completeClass 35 (span 35) (span_le 35) m) sub q nn ?_
  change avg (fun x => avg (fun h => Masks.ind (paidEvent 35 m z s A x h))) ≤ _
  rw [refreshMean k]
  let P := pinnedFee 35 m s A
  let fee := (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q
  refine le_trans (b := avg fun x => avg (P (Close.anchor 35 9 z s.2 x)))
    (avgMono fun x => avgMono fun h => Eighth.invoice (A:=A) (z:=z) (p:=35) (by decide) ord s x h) ?_
  rw [mul_assoc]
  exact mean s z A ord (fun _ h => packet.population (by decide) h) (fun _ _ => rfl) fee bound
#print axioms mean
#print axioms physicalPaid
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
