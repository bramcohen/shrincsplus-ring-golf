import RootFitsPayload
namespace Short2755.Primary.RootGame.FitsCert
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Distinct
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I J K A B : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]
    [Fintype A] [Fintype B]

def mix (α : Law A) (β : A → Law B) : Law B where
  wt b := α.ev fun a => (β a).wt b
  pos b := sum_nonneg fun a _ => mul_nonneg (α.pos a) ((β a).pos b)
  unit := by
    rw [←interchange]
    simp only [Law.unit,const]

theorem mixEv (α : Law A) (β : A → Law B) (f : B → ℚ) :
    (mix α β).ev f = α.ev fun a => (β a).ev f := by
  change (∑ b, (∑ a, α.wt a * (β a).wt b)*f b) = _
  simp only [Law.ev,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

def push [DecidableEq B] [Nonempty A] (m : A → B) : Law B where
  wt b := umean A fun a => if m a = b then 1 else 0
  pos b := umean_nonneg (fun _ => by split <;> norm_num)
  unit := by
    unfold umean
    rw [←sum_div,sum_comm]
    simp [Fintype.card_ne_zero]

theorem pushEv [DecidableEq B] [Nonempty A] (m : A → B) (f : B → ℚ) :
    (push m).ev f = umean A fun a => f (m a) := by
  change (∑ b, (umean A fun a => if m a = b then 1 else 0)*f b) = _
  unfold umean
  simp only [div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  simp

open scoped Classical in
def after (ρ : Law J) (k : K) : ℕ → (J → ℕ) → Law (K × Sample J)
  | 0,c => push (fun H : Body c => (k,record c H))
  | n+1,c => mix ρ (fun j => after ρ k n (tick c j))

theorem afterEv (ρ : Law J) (k : K) (n : ℕ) (c : J → ℕ) (f : K × Sample J → ℚ) :
    (after ρ k n c).ev f = roll ρ
      (fun t => umean (Body t) fun H => f (k, record t H)) n c := by
  classical
  induction n generalizing c with
  | zero => rw [after,roll,pushEv]
  | succ n ih => simp only [after,mixEv,ih,roll]

variable (L : Layout J K) (r : Row)
def model : Law (K × Sample J) :=
  mix L.ν (fun k => after (L.draws k) k (2^40+r.cap) (fun _ => 0))

theorem modelEv (f : K × Sample J → ℚ) :
    (model L r).ev f = L.ν.ev fun k => roll (L.draws k)
      (fun t => umean (Body t) fun H => f (k, record t H)) (2^40+r.cap) (fun _ => 0) := by
  simp only [model,mixEv,afterEv]

theorem mean (g : ℚ → ℚ) (hg : g 0 = 0) (j : J) :
    (model L r).ev (fun i => g (score L j i)) = L.ν.ev fun k => roll (L.draws k)
      (fun t => masked L.cls L.sets (pay g) k j (t j)) (2^40+r.cap) (fun _ => 0) := by
  rw [modelEv]
  simp only [oneSite L g hg]

theorem fits (g : ℚ → ℚ) (hg : g 0 = 0) (hp : ∀ v, 0 ≤ v → 0 ≤ g v) :
    Fits L (model L r) r (fun j i => g (score L j i)) := by
  refine ⟨pay g,payGood g hp,mean L r g hg,?_⟩
  intro j l h
  rw [modelEv]
  simp only [twoSites L g hg _ _ _ h,le_refl]

theorem raw : Fits L (model L r) r (score L) :=
  fits L r id rfl (fun _ h => h)

theorem clipped : Fits L (model L r) r (litAt (score L)) := by
  have hd := (repricing .equal).1
  refine fits L r (fun z => clip z/2^127) ?_ ?_
  · simp [clip,hd.le]
  · exact fun v h => div_nonneg (le_min h (by positivity)) (by positivity)

theorem aggregate : Aggregate L (model L r) r (score L) := by
  intro g hg
  unfold Distinct.total
  rw [interchange,interchange]
  refine sum_congr rfl fun j _ => (mean L r g hg j).trans ?_
  congr 1
  funext k
  rw [first]
  by_cases hj : j ∈ L.sets k
  · rw [L.live k j hj]
  · simp [masked,hj,Distinct.empty]

theorem nonnegative (j : J) (i : K × Sample J) : 0 ≤ score L j i := by
  unfold score
  split
  · apply valueNN
  · exact le_rfl
#print axioms raw
#print axioms clipped
#print axioms aggregate
end
end Short2755.Primary.RootGame.FitsCert
