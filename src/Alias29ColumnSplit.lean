import Alias29ColumnMerge
/- Independent tables and private coins, adapted from S2795.RedProjGen and RedProjGame.
Regenerate via alias29_column_projection.py. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

attribute [local irreducible] frame tab
variable (dec : BitVec 256 → Option Answer)
theorem absorbs_SH (D : Finset Query) : HashAbsorbs D (SH dec D) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : frame q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    have h := absorbs_tableDraw D q hqD γ fun h => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH h fib T)
    simpa only [bind_assoc, pure_bind] using h
  | some rm =>
    obtain ⟨r, m⟩ := rm
    have eq := frame_eq.mp hmq
    subst q
    rw [unif_fiber_split_bind dec]
    trans 𝒮[decodeLaw dec >>= fun o => tableDraw D >>= fun g => unifFiber dec o >>= fun v => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) (Function.update fib ((r, m), o) v) (Function.update T (r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      rw [swap2]
      apply evalSPMF_bind_congr'; intro g
      apply evalSPMF_bind_congr'; intro v
      apply evalSPMF_bind_congr'; intro fib
      apply evalSPMF_bind_congr'; intro T
      rw [mergeH_update_H _ _ _ _ _ o]
    trans 𝒮[decodeLaw dec >>= fun o => tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) fib (Function.update T (r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      apply evalSPMF_bind_congr'; intro g
      exact tab_absorb (fun k : (Salt × Message) × Option Answer => unifFiber dec k.2) ((r, m), o)
        fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib (Function.update T (r, m) o))
    rw [swap2]
    apply evalSPMF_bind_congr'; intro g
    rw [swap2]
    apply evalSPMF_bind_congr'; intro fib
    exact tab_absorb (fun _ : Salt × Message => decodeLaw dec) (r, m) fun T => k (mergeH (extend D ∅ g) fib T)

/-- **The fresh answers, drawn through the digest table.** `k` may read the hash only on `D`. -/
theorem hash_split (D : Finset Query) {γ : Type} (k : Hash → ProbComp γ) (hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) :
    𝒮[tableDraw D >>= fun g => k (extend D ∅ g)] =
      𝒮[tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib T)] := by
  have h := absorbs_unique (absorbs_tableDraw D) (absorbs_SH dec D) k hk
  unfold SH at h
  simpa only [bind_assoc, pure_bind] using h

/-- On the support the answers decode to the digest table. -/
theorem dec_fib {fib : FibTab} {T : DigTab} (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec)) (r : Salt) (m : Message) :
    dec (fib ((r, m), T (r, m))) = T (r, m) := by
  refine mem_support_unifFiber dec ?_ (mem_support_tab hf ((r, m), T (r, m)))
  have h := mem_support_tab hT (r, m)
  have h' : T (r, m) ∈ support (dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := by
    exact h
  rw [support_map] at h'
  obtain ⟨a, _, e⟩ := h'
  exact ⟨a, e⟩


#print axioms hash_split
#print axioms dec_fib
end Short2755.Primary.RootGame.Alias29.External.Projection
