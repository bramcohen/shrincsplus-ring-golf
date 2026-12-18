import SiblingEnvelope
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem edgeMove {x : Phys} {v w : Path} {n : ℕ} (eq : cut x v = cut x w)
    (hn : n < 42) (h : touch (edge v n) (edge (liftPath x) n)) :
    edge v n = edge w n := by
  have k := congrFun eq n
  rw [cut,if_pos ⟨hn,h⟩,cut] at k
  split at k
  · exact Option.some.inj k
  · contradiction

variable (i : Fin 31) (x : Phys) (v : Helpers i) (R : Matrix (load i))
def early (s : Index) (a : Word) :=
  ∀ r < 14, code 16 r = s.val →
    ∀ d < width 16 r, offset r + d < 42 →
    visit 16 (sites v 0) r (d+1) (Rank.endpoint 16 (liftPath x) r d) ∨
    ∃ j, Rank.endpoint 16 (v j) r d = Rank.endpoint 16 (liftPath x) r d ∧
      digit s a d ≤ digit s (R s j) d

theorem restrict (hi : layer i = 0) (B : Helpers i) (a0 : inside x v B) (s : Index) (a : Word)
    (f : forced i B R x s a) : early i x v R s a := by
  unfold forced at f
  rw [show TrioCross.U i = 16 by rw [TrioCross.U,hi,pow_zero,mul_one]] at f
  intro r hr c d hd short
  have e : ¬(r=13 ∧ 1≤d) := by
    rintro ⟨rfl,t⟩
    have : offset 13 = 41 := by decide
    omega
  have ne : ¬(r=13 ∧ d=2) := by omega
  rcases f r hr c d hd ne with h | ⟨a,b,_⟩ | ⟨j,h,b⟩
  · left
    obtain ⟨_,⟨j,rfl⟩,h⟩ := h
    change pos 16 (tag (B j) 0) r (d+1) = _ at h
    refine ⟨tag (v j) 0,⟨j,rfl⟩,?_⟩
    rw [(pairRead (B j) hr hd ne).1,(pairRead (liftPath x) hr hd ne).2] at h
    have t := edgeMove (a0 j).2 short (.inr (.inr (.inl h)))
    rw [(pairRead (v j) hr hd ne).1,(pairRead (liftPath x) hr hd ne).2,←t]
    exact h
  · exact (e ⟨a,b⟩).elim
  · refine .inr ⟨j,?_,b⟩
    rw [(pairRead (B j) hr hd ne).2,(pairRead (liftPath x) hr hd ne).2] at h
    have t := edgeMove (a0 j).2 short (.inr (.inr (.inr h)))
    rw [(pairRead (v j) hr hd ne).2,(pairRead (liftPath x) hr hd ne).2,←t]
    exact h

def prefixPrice := ActiveCert.size i / 2^48 * ∏ s, umean Word (fun a =>
  if early i x v R s a then 1 else 0)

theorem prefixBound (hi : layer i = 0) (B : Helpers i) (h : inside x v B) :
    joined i B R x ≤ prefixPrice i x v R := by
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (ActiveCert.positive i) (by positivity))
  apply prod_le_prod (fun _ _ => umean_nonneg fun _ => by split <;> norm_num)
  intro s _
  apply umean_mono
  intro a
  split
  next k => rw [if_pos (restrict i x v R hi B h s a k)]
  next => split <;> norm_num
#print axioms prefixBound
end
end Short2755.Primary.Trio.Track.Both
