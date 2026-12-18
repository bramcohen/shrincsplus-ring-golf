import Uniform2754SmallCohort
import Uniform2754ChainCompactFullPreparedAll
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option exponentiation.threshold 240000

def stripe (q u b k x : ℕ) :=
  upto (if b=0 then 0 else Page.cap q-k-x) fun y =>
    cohort Prepared.db Page.Rows.blob (Page.Dataset.store q u) q u b k x y

def sectionAt (q u b k : ℕ) :=
  upto (if b=0 then 0 else Page.cap q-k) (stripe q u b k)

def pageAt (q u b : ℕ) := upto (min 8 (Page.cap q)) (sectionAt q u b)

def Supported (q u b : ℕ) :=
  ∀ s, Page.support (Page.Dataset.store q u) q b s →
    ChainDetailed.Available Page.Rows.blob (Page.Dataset.store q u) q u b s

theorem pagePaid (q u b : ℕ) (av : Supported q u b) (h : pageAt q u b = true) :
    ChainDetailed.Paid Page.Rows.blob (Page.Dataset.store q u) q u b := by
  apply allRows Prepared.db _ _ _ _ _ Prepared.good av
  intro k x y hk hx hy
  exact atIndex (atIndex (atIndex h k hk) x hx) y hy

def Standard (q u b : ℕ) :=
  2 ≤ q ∧ q ≤ 28 ∧ Width u ∧ b < 11 ∧ (b < 5 ∨ u = 16)

theorem join (av : ∀ q u b, Standard q u b → Supported q u b)
    (h : ∀ q u b, Standard q u b → pageAt q u b = true) :
    ChainDetailed.Certified Page.Rows.blob Page.Dataset.store := by
  intro q hq hQ u hu b hb
  by_cases z : q = 1
  · subst q
    exact First.paid_all u b hu hb
  have use (v : ℕ) (std : Standard q v b) := pagePaid q v b (av q v b std) (h q v b std)
  by_cases early : b < 5
  · exact use u ⟨by omega,hQ,hu,hb,.inl early⟩
  rw [Reuse.reuse _ q u b hq hQ (by omega) hb]
  exact use 16 ⟨by omega,hQ,by left; rfl,hb,.inr rfl⟩
#print axioms join
end Uniform2754.Small.Panel
