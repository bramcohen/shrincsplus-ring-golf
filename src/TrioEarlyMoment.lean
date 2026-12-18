import TrioEarlyPool
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
variable {q : ℕ} {S : Finset (Fin q)} {r : Rates} {P : Pool q}
def pooled (S : Finset (Fin q)) (P : Pool q) (x : Batch q) := ∑ j ∈ S, P.F j x
private theorem addBound (h : Fits S r P) (j : Fin q) (hj : j ∈ S) :
    umean (Batch q) (fun x => P.F j x-P.A j (x j)) ≤ seen r S.card Sᶜ.card := by
  have ht := extraCost h j hj j (fun _ => 1) 1 (by norm_num) (by intro; norm_num) (by simp)
  simpa only [if_true,mul_one,umean_const,add_zero] using ht

theorem firstBound (h : Fits S r P) :
    umean (Batch q) (pooled S P) ≤ firstMoment r S.card Sᶜ.card := by
  have each (j) (hj : j ∈ S) :
      umean (Batch q) (P.F j) ≤ r.p + seen r S.card Sᶜ.card := by
    have tt := addBound h j hj
    have eq (a b : ℚ) : a-b=a+(-1)*b := by ring
    simp only [eq,umean_add,umean_mul_left,coordAvg] at tt
    linarith only [tt,h.main j hj]
  unfold pooled firstMoment
  rw [umean_sum]
  exact (sum_le_sum each).trans (by rw [sum_const,nsmul_eq_mul])

theorem poolDiag (h : Fits S r P) (j) (hj : j ∈ S) :
    umean (Batch q) (fun x => (P.F j x)^2) ≤ r.p+(2*r.m-1)*seen r S.card Sᶜ.card := by
  apply (umean_mono (h.diag j hj)).trans
  rw [umean_add,umean_mul_left,coordAvg]
  exact add_le_add (h.main j hj) (mul_le_mul_of_nonneg_left (addBound h j hj) (by linarith [h.size]))

theorem poolPair (h : Fits S r P) (j k) (hj : j ∈ S) (hk : k ∈ S) (ne : j ≠ k) :
    umean (Batch q) (fun x => P.F j x*P.F k x) ≤ crossMoment r S.card Sᶜ.card := by
  have nn : 0 ≤ seen r S.card Sᶜ.card := by
    have pos : (1:ℚ) ≤ S.card := by exact_mod_cast (card_pos.mpr ⟨j,hj⟩ : 0<S.card)
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.nn.fixed)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr pos) h.nn.alt) h.nn.other)
  have one (a b) (ha : a ∈ S) (hb : b ∈ S) (e : a ≠ b) :
      umean (Batch q) (fun x => (P.F a x-P.A a (x a))*P.V b (x b)) ≤
      seen r S.card Sᶜ.card*r.raw + r.m*r.alt*r.other := by
    have t := extraCost h a ha b (P.V b) r.m h.nn.m
      (fun d => ⟨(h.pos b hb d).2.1,(h.pos b hb d).2.2.1⟩) (by intro n; exact absurd n e.symm)
    rw [if_neg e.symm] at t
    exact t.trans (add_le_add (mul_le_mul_of_nonneg_left (h.raw b hb) nn) le_rfl)
  have pt (x : Batch q) : P.F j x*P.F k x ≤ P.A j (x j)*P.A k (x k) +
      (P.F j x-P.A j (x j))*P.V k (x k) + (P.F k x-P.A k (x k))*P.V j (x j) := by
    have a := h.value j hj x
    have b := h.value k hk x
    nlinarith only [mul_le_mul_of_nonneg_left b.2 (sub_nonneg.mpr a.1),
       mul_le_mul_of_nonneg_left (a.1.trans a.2) (sub_nonneg.mpr b.1)]
  apply (umean_mono pt).trans
  rw [umean_add,umean_add,coordProd j k ne]
  have base := mul_le_mul (h.main j hj) (h.main k hk)
    (umean_nonneg fun d => (h.pos k hk d).1) h.nn.p
  unfold crossMoment
  linarith only [base,one j k hj hk ne,one k j hk hj ne.symm]
theorem secondBound (h : Fits S r P) :
    umean (Batch q) (fun x => (pooled S P x)^2) ≤ secondMoment r S.card Sᶜ.card := by
  let d := r.p+(2*r.m-1)*seen r S.card Sᶜ.card
  let c := crossMoment r S.card Sᶜ.card
  have block (j) (hj : j ∈ S) (k) (hk : k ∈ S) :
      umean (Batch q) (fun x => P.F k x*P.F j x) ≤ if j=k then d else c := by
    split
    · subst k
      simp only [←pow_two]
      exact poolDiag h j hj
    exact poolPair h k j hk hj (Ne.symm (by assumption))
  simp only [pooled,pow_two,sum_mul,mul_sum,umean_sum]
  apply (sum_le_sum fun j hj => sum_le_sum (block j hj)).trans
  rw [←sum_product']
  exact (diagonalSum S d c).le.trans (le_of_eq (by unfold secondMoment d c; ring))
#print axioms secondBound
end Early
end Window
end
end Short2755.Primary.TrioCross
