import Uniform2754LateWeightedGrows
import Uniform2754LateWeightedSum

/-! With five or more centered lanes each continuation starts at run zero.
Its flag and rank price no longer depend on the number of survivors. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank
namespace Stage

def atK (B : Stage) (k : ℕ) := {B with k := k}
def channel (B : Stage) (p f : Bool) (n : ℕ) := B.D.V n p 0 f

structure Tail (B : Stage) (r R : ℚ) : Prop extends B.Good where
  pos : 0 ≤ R
  cap : B.P+r ≤ 2*R
  growth : ∀ p f, Growth B.P r (B.channel p f)

def nextFlag (B : Stage) (extra fresh : Bool) :=
  if B.t%4 = 3 then false else B.f || setNow B.r B.t 5 extra fresh

def fee (B : Stage) (extra fresh : Bool) (a : Check) :=
  ratio (B.t/4) B.d 5 (B.t == B.r.last) a * blockFee B.t (B.t == B.r.last) *
    updateFee B.r B.A.H B.A.Z B.t B.f (setNow B.r B.t 5 extra fresh)

variable {B : Stage} {r R : ℚ}

theorem Good.fee_nn (h : B.Good) (extra fresh : Bool) (a : Check) :
    0 ≤ B.fee extra fresh a := by
  unfold fee
  apply mul_nonneg
  · unfold ratio blockFee
    split <;> positivity
  · unfold updateFee
    split
    · exact ticket_nn h.ok _
    · exact zero_le_one

theorem large_go (B : Stage) {k : ℕ} (hk : 5 ≤ k) (n : ℕ) (p extra fresh : Bool)
    (a : Check) :
    (B.atK k).go n p extra fresh a =
      B.fee extra fresh a * B.channel p (B.nextFlag extra fresh) n := by
  have eq : setNow B.r B.t k extra fresh = setNow B.r B.t 5 extra fresh := by
    simp [setNow,show (k != 0) = true by simp; omega]
  have st : streak B.d k n a = 0 := by
    cases a <;> simp [streak,not_lt.mpr hk,show ¬ k ≤ 3 by omega]
  have rate : ratio (B.t/4) B.d k (B.t == B.r.last) a =
      ratio (B.t/4) B.d 5 (B.t == B.r.last) a := by
    cases a <;> simp [ratio,charge,show ¬ k ≤ 3 by omega]
  simp only [atK,go,child,eq,st,rate,ite_self,fee,channel,nextFlag]

theorem weight_eq (B : Stage) {k i m : ℕ} (hi : i ≤ k)
    (hm : (m == 2).toNat ≤ 2*B.p.toNat) :
    (B.atK k).weight (nextCount i m) (B.mult m) =
      B.P^(2*B.p.toNat-(m == 2).toNat) * B.mult m / 4 * (B.P^(k-i)/2^k) := by
  have eq : k + 2*B.p.toNat - nextCount i m = (2*B.p.toNat-(m == 2).toNat) + (k-i) := by
    unfold nextCount
    omega
  change B.P^(k + 2*B.p.toNat - nextCount i m) * B.mult m / 2^(k+2) = _
  rw [eq,pow_add,pow_add]
  ring

#print axioms large_go
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
