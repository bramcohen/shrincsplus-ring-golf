import Alias29ContactsPairCutCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {a w y : Path} {s rad d : ℕ} {r : Choice}
theorem silence (e : Released a w (s+d) rad) (hr : rad ≤ 4) :
    ∀ n,d ≤ n → n < 4 → slot a w s n=.silent := by
  apply quiet
  · apply Bool.eq_false_iff.mpr
    intro h
    have b := (sameCenter ..).mp h
    obtain ⟨v,g,z,l,u⟩ := e
    rw [b] at g
    unfold Geometry.same at g
    omega
  intro n l u
  apply Bool.eq_false_iff.mpr
  intro h
  have k := (arrivalEq ..).mp h
  rw [show s+n=s+d+(n-d) by omega] at k
  have c := ageDemand e (Or.inl k)
  omega

def Prefix (N : ℕ) (a y : Path) :=
  (∀ t,t ≤ N → a.site t=y.site t) ∧ (∀ t,t < N → a.dir t=y.dir t)

theorem sameRun (m : Choice.Matches a w s r) (h : Prefix (s+r.shape.finalBit) a y) :
    Choice.Matches y w s r := by
  have bound : r.radius ≤ 4 := by
    cases r <;> simp [Choice.radius] <;> split <;> decide
  have rest : Models y w s r.run := by
    refine ⟨m.1.1,fun n u => ?_⟩
    rw [←m.1.2 n u]
    by_cases c : n<r.shape.finalBit
    · unfold slot event
      rw [h.1 (s+n) (by omega),h.2 (s+n) (by omega)]
    have active : r.shape≠.dark := by
      intro t
      rw [t] at c
      change ¬n<4 at c
      contradiction
    have off : (r.shape.atSlot 3).live ≠ true := by
      intro live
      rw [(liveStop (Choice.valid m) live).1] at c
      omega
    have e := Choice.released m active off
    have e' := e
    unfold Released at e'
    rw [h.1 _ le_rfl] at e'
    exact (silence e' bound n (by omega) u).trans (silence e bound n (by omega) u).symm
  refine ⟨rest,?_⟩
  cases r with
  | plain => trivial
  | muted i o z =>
    have p : s+i<s+(Choice.muted i o z).shape.finalBit := by
      simp [Choice.shape,Run.finalBit]
    exact ⟨m.2.1,m.2.2.1,(h.1 _ p.le).symm.trans m.2.2.2.1,
      (h.2 _ p).symm.trans m.2.2.2.2⟩
#print axioms sameRun
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
