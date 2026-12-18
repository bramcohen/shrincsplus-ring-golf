import Uniform2754ChainCompactFullFirst
namespace Uniform2754.Small.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry ChainCompact ChainCompact.Full ChainCompact.Page.Dataset ChainDetailed
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem bankEq (q u b : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 28) (hb : 5 ≤ b) :
    Packed.Series.bank q u b = Packed.Series.bank q 16 b := by
  have e (a : ℕ → ℕ → ℕ) : Packed.Series.lookup a u b = Packed.Series.lookup a 16 b := by
    simp only [Packed.Series.lookup,if_pos hb]
  interval_cases q <;> exact e _

theorem reuse (blob : Blob) (q u b : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 28)
    (lo : 5 ≤ b) (hi : b < 11) :
    Paid blob (store q u) q u b = Paid blob (store q 16) q 16 b := by
  have be := bankEq q u (b+1) hq hQ (by omega)
  have te : tags q u b = tags q 16 b := by interval_cases b <;> rfl
  have tn : tags q u (b+1) = tags q 16 (b+1) := by interval_cases b <;> rfl
  have se : Packed.shape u b = Packed.shape 16 b := by interval_cases b <;> rfl
  have re : Packed.num u b = Packed.num 16 b := by interval_cases b <;> rfl
  have de : Packed.den u b = Packed.den 16 b := by interval_cases b <;> rfl
  have sk : Packed.skip u b = Packed.skip 16 b := by interval_cases b <;> rfl
  unfold Paid Available ChainDetailed.loaded matrixAt Page.support Page.present accepts rates
  unfold Full.prices Full.W Full.P Full.Z Full.fee Full.rad Full.localPrice Full.amount Full.role
  unfold Page.lane Page.shape Page.tag Page.code store A D N Packed.hist Packed.denominator
  simp only [te,tn,se,re,de,sk,be]
#print axioms reuse
end Uniform2754.Small.Reuse
