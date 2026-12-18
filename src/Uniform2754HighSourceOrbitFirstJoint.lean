import Uniform2754HighSourceOrbitFirstFactor
import Uniform2754HighSourceOrbitFirstCut
import Uniform2754HighSourceOrbitFirstFreeze
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
def joint (k : Fin 3) (B : ℕ) (r : Bool) (A : Family n)
    (S : Finset (Fin n)) (v : Fin n → Role) (y : Site) (b : Bucket n) :=
  history A b ∧ ∀ i∈S, visit k B ⟨y,r⟩ (v i) (b i)

theorem jointEq (k : Fin 3) (B : ℕ) (r : Bool) (A : Family n)
    (S : Finset (Fin n)) (v : Fin n → Role) (y : Site) :
    joint k B r A S v y = history (chooseWord k A S
      (fun i => B+(v i).lag) (fun i => landing r (v i).lag (v i).offset)
      (fun i => (v i).bits) y) := by
  funext b
  apply propext
  have eq (i : Fin n) : chooseWord k A S
      (fun i => B+(v i).lag) (fun i => landing r (v i).lag (v i).offset)
      (fun i => (v i).bits) y i (b i) ↔
      A i (b i) ∧ (i∈S → visit k B ⟨y,r⟩ (v i) (b i)) := by
    by_cases hi : i∈S
    · simp only [chooseWord,if_true,readVisit,hi,true_implies]
    simp [chooseWord,hi]
  simp only [joint,history,eq,forall_and]

theorem jointPrice {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S) (j : Fin n → ℕ)
    (vis : ∀ i∈S,Exposed k (t+j i) (A i)) (hj : j a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46) :
    (∑ y, probability (joint k B r A S v y))/2048 ≤
      probability (history A) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (j i) := by
  simp_rw [jointEq]
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<2048)]
  refine le_trans (tradeWords k A S ha t (fun i => B+(v i).lag) j
    (fun i => landing r (v i).lag (v i).offset) (fun i => (v i).bits)
    vis (oneLanding _ _ _) hj (fun _ _ => by omega) endTime) ?_
  exact le_of_eq (by ring)

theorem physicalVisits {k : Fin 3} {B : ℕ} (r : Bool) {A : Family n}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S)
    (D : Fin n → Option Spot) (vis : ∀ i,Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : stamp D a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    {Q : Ticket → Prop} {w : ℕ} (e : Exposed k w Q) (early : w+11≤B)
    (bs : List Bool) (late : B+bs.length≤46) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs) *
      probability (joint k B r (held k f t g A D) S v ((Event.path k x).site B))) ≤
      probability Q / 2^bs.length *
      (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (stamp D i)) := by
  exact (cutWord k B bs w e early late _ (fun _ => probNN _)).trans
    (mul_le_mul_of_nonneg_left (jointPrice r v ha (stamp D)
      (fun i _ => freeze D vis time i) hj cut endTime) (div_nonneg (probNN _) (by positivity)))
#print axioms physicalVisits
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
