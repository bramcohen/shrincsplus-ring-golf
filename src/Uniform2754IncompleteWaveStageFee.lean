import Uniform2754IncompleteWaveHistory
import Uniform2754IncompleteWaveRecordSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)
open _root_.Uniform2754.IncompleteLaw (Spec)

variable {ι : Type}

def recordFee (D : WordBlock) (s : Slip n) (r u : Finset (Fin n)) (p : ℚ≥0) :=
  s.fixed r * (D.ret^u.card * p)

theorem stageFeeLe (D : WordBlock) (G : Group) (T : Vec Cut ℚ≥0)
    (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r) (word : D.word = earlyTable S)
    (B lo hi : ℕ) (pen : ℚ≥0) (group : G = groupOf capacity28 B 28 29 lo hi pen)
    (K V : Finset (Fin n)) (a k : ℕ) (hk : K.card = k) (hv : V.card = a-k)
    (good : Bool) (m i : ℕ) (v : Mon) (x y : ℕ) (mem : v ∈ G.mons good m a)
    (E F : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e)
    (A : Finset ι) (u : ι → Stage n) (z : ι → Slip n) (R U : ι → Finset (Fin n))
    (hist : ∀ j ∈ A, History (u j) K V a good m i)
    (valid : ∀ j ∈ A, z j ∈ (u j).choices B pen ∧
      (z j).part true = E ∧ (z j).part false = F ∧
      R j ∈ (z j).names.powersetCard v.l ∧ U j ⊆ (u j).departed)
    (p : ι → ℚ≥0)
    (rest : ∀ C ⊆ A, ∀ w s r d, (∀ j ∈ C, u j = w ∧ z j = s ∧ R j = r ∧ U j = d) →
      ∑ j ∈ C, p j ≤ x.factorial * nextMass D G T i (v.l+d.card) x y) :
    ∑ j ∈ A, namedRun S K V (u j).x * recordFee D (z j) (R j) (U j) (p j) ≤
      limitFee D G T a k good m v x y i := by
  refine historyLe D G T S hc hr word K V a k hk hv good m i v x y A u
    (fun j => recordFee D (z j) (R j) (U j) (p j)) hist ?_
  intro C sub w hw same
  have mon : v ∈ (groupOf capacity28 B 28 29 lo hi pen).mons good m a := group ▸ mem
  rw [mul_assoc, mul_sum]
  refine recordLe B lo hi pen good m a v mon w.ownersᶜ E F w.departed he hf
    C z R U ?_ _ _ ?_
  · intro j hj
    have d := valid j (sub hj)
    rw [same j hj,Stage.choices,hw.flag,hw.mask,hw.count] at d
    exact d
  intro I si s r d key
  have b := rest I (Subset.trans si sub) w s r d fun j hj => ⟨same j (si hj),key j hj⟩
  refine le_trans (b := s.fixed r * (D.ret^d.card * ∑ j ∈ I, p j)) ?_ ?_
  · rw [mul_sum,mul_sum]
    exact le_of_eq (sum_congr rfl fun j hj => by
      rw [(key j hj).1,(key j hj).2.1,(key j hj).2.2]; rfl)
  refine mul_le_mul' le_rfl (le_trans (mul_le_mul' le_rfl b) ?_)
  exact le_of_eq (by ring)

#print axioms stageFeeLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
