import Uniform2754OrdinarySecond
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Contacts.Wave Finset Batch Partial Partial.Flex Partial.Flex.Wide.History2754
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {p : Tapes H} {f : FrameOf}
    {t w q z : ℕ}

def need (q z t w : ℕ) := w - residual q z t 10 w - q*2

theorem clippedPair (s : H → ℕ) (K M : ℕ)
    (total : K ≤ ∑ a, s a) (cap : ∀ a, s a ≤ M) :
    K * (K-M) ≤ ∑ a, min (s a) K * ∑ b ∈ univ.erase a, min (s b) (K-M) := by
  have h := clipSum s K total
  refine (Nat.mul_le_mul_right (K-M) h).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  apply Nat.mul_le_mul_left
  apply clipSum
  rw [←add_sum_erase _ _ (mem_univ a)] at total
  have := cap a
  omega

theorem noRoot (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (no : ¬∃ a, f.marker p t 0 0 a) (ht : 29 ≤ t) (he : t ≤ 36)
    (hq : Fintype.card H ≤ q) (valid : Wave.valid q z) :
    let K := need q z t 512
    let s := pts f p t 512
    K * (K-254) ≤ ∑ a, min (s a) K * ∑ b ∈ univ.erase a, min (s b) (K-254) := by
  apply clippedPair
  · exact excess j v (by omega) (by omega) (by decide) (by decide) hq valid 2
  intro a
  by_cases b : 0 < pts f p t 512 a
  · exact (small no b).1
  omega

theorem withRoot (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    {a : H} (yes : f.marker p t 0 0 a)
    (bad : ¬∀ b, ∃ i, Pair (p.pos i t) (step f.site b))
    (ht : 29 ≤ t) (he : t ≤ 36) (hq : Fintype.card H ≤ q) (valid : Wave.valid q z) :
    let K := need q z t 768 - 510
    K ≤ ∑ b ∈ univ.erase a, min (pts f p t 768 b) K := by
  apply clipSum
  have q' : need q z t 768 ≤ ∑ b, pts f p t 768 b :=
    excess j v (by omega) (by omega) (by decide) (by decide) hq valid 2
  rw [←add_sum_erase _ _ (mem_univ a)] at q'
  by_cases b : 0 < pts f p t 768 a
  · have := (wide ⟨a,yes⟩ bad b).1; omega
  omega

theorem physical (k : Fin 3) {n i : ℕ} {a : Bucket n} {r : _root_.Alias29.Digest.Ticket}
    (h : deepAt i k n a r) (l : 28 ≤ i) (u : i ≤ 35) (hn : n ≤ 28) :
    ∃ w ∈ ({512,768} : Finset ℕ), ∀ b : Fin n,
      90 ≤ ∑ c ∈ univ.erase b, pts (firstFrame k r i) (Event.tapes k a) (i+1) w c := by
  have d := h.2.2.1
  have e := (h.1.1 i h.2.1).resolve_right (fun w => d (Or.inr w))
  have j : Joined (Event.tapes k a) (46-(i+1)) (i+1) (firstFrame k r i).site := by
    rw [show 46-(i+1)=45-i by omega]
    exact e
  obtain ⟨w,m,p,_⟩ := two j (fun x => d (Or.inl x)) h.2.2.2.1 (by omega) (by omega)
    (by simpa using hn)
  exact ⟨w,m,p⟩
#print axioms physical
#print axioms noRoot
#print axioms withRoot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
