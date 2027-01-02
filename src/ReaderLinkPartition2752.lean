import ReaderLinkMixed2752

/-! Exact addresses of the additional diagnostic steps. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Reader.PM (Tab)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Exposure
open PoolReadout (Basis secret tape)
variable {Ω V E K : Type} [Fintype Ω] [Fintype E] {D : Finset Query} {Q : ℕ}
    {a : Adversary size} {Y : Draw Ω Empty V (Q-6) D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout Y a sites E)
open OracleComp


open _root_.Alias29.Images.Pk (pkRootOf)


open _root_.Alias29.Images
open _root_.Alias29.U2752
open _root_.Uniform2752.Reader.Program (queryList queryList_bind)

def internalCall (sk : SecretKey) (h : Hash) (q : Query) :=
  (∃ m, q ∈ queryList h (programs .sign (sk,m))) ∨
  q ∈ queryList h (Top.root Top.scanFull sk)

theorem extra_queries (sk : SecretKey) (h : Hash) :
    let v := evalWithAnswerFn h (enriched sk)
    queryList h (diagnose sk) = queryList h (Top.root Top.scanFull sk) ++
      [Pk.merge v.1,Pk.repeatQ 0 v.2.1,Pk.repeatQ 1 v.2.2] := by
  simp only [diagnose_eval]
  unfold diagnose
  rw [queryList_bind]
  rfl

theorem setup_partition (z : Ω × Half × Half) {q : Query}
    (inD : q ∈ D) (kind : Physical.treeKind (_root_.Alias29.U2752.PacketClassifier.classifyQuery q))
    (miss : ¬ internalCall (key z.2.1 z.2.2) (extend D ∅ (lastTableAt Y z)) q) :
    let v := canonical (fullFrame u z)
    q = Pk.merge v.1 ∨ q = Pk.repeatQ 0 v.2.1 ∨ q = Pk.repeatQ 1 v.2.2 ∨ q ∈ hidden D (fullFrame u z).2.1.val := by
  intro v
  by_cases a₁ : q = Pk.merge v.1
  · exact .inl a₁
  by_cases a₂ : q = Pk.repeatQ 0 v.2.1
  · exact .inr (.inl a₂)
  by_cases a₃ : q = Pk.repeatQ 1 v.2.2
  · exact .inr (.inr (.inl a₃))
  refine .inr (.inr (.inr (mem_filter.mpr ⟨inD,?_,kind⟩)))
  intro hq
  have hit := ((all_used secret (u.index z).1 (lastTableAt Y z) q).mp hq).2
  rw [u.secretAt] at hit
  apply miss
  rcases hit with sign | diag
  · exact .inl sign
  · rw [extra_queries,← canonical_eq u z,List.mem_append] at diag
    rcases diag with top | pair
    · exact .inr top
    · change q ∈ [Pk.merge v.1,Pk.repeatQ 0 v.2.1,Pk.repeatQ 1 v.2.2] at pair
      simp [a₁,a₂,a₃] at pair

#print axioms extra_queries
#print axioms setup_partition
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
