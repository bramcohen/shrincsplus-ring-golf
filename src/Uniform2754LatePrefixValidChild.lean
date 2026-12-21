import Uniform2754LatePrefixChildFacts

/-! Stability of the account, active set and rank register does not
depend on which representative was used to build the child. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem valid_child (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w) :
    Coherent k q (t+1) (childFrame k t u μ p D l w) := by
  let a := childFrame k t u μ p D l w
  have fixed (v : Sample n j) (hit : v.hit q (t+1) a) :
      Same k (t+1) w v ∧ Coincide k (t+1) w v := by
    obtain ⟨pos,e⟩ := child_hit.mp hit
    have hv := e.old hw pos
    exact ⟨e.same hw hv z,e.coincide z hw hv (ok.2 w v hw hv)⟩
  have hi : t < 46 := by omega
  have nn : 0 ≤ nextRank k t u μ p l w := nextRank_nn z.nn
  refine ⟨⟨mul_nonneg nn (prod_nonneg fun _ _ => Nat.cast_nonneg _),
    nextMask k t μ w,_,nextDiscount k t u D w,?_,cut_ready hi z w,nn,
    fun v hv => child_facts sound hj le ok z hw ids hv,?_⟩,?_⟩
  · exact (z.target.later (Nat.le_succ t)).both (exposedDir k hi _)
  · intro b c hb hc
    obtain ⟨ab,_⟩ := fixed b hb
    obtain ⟨ac,_⟩ := fixed c hc
    exact ⟨ab.center.symm.trans ac.center,ab.dates.symm.trans ac.dates⟩
  · intro b c hb hc i
    obtain ⟨ab,bg⟩ := fixed b hb
    have cg := (fixed c hc).2
    rw [←ab.dates]
    dsimp only
    intro pos
    exact (bg i pos).symm.trans (cg i pos)

#print axioms valid_child
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
