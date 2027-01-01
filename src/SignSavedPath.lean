import SignPathTables
import SignHistoryToHT2
import SignSelectedSetup
import SignMemoryRetry

/-! Save the selected top records once and reuse their links, labels and
leaf metadata on the paid path. The table comes from the loaded image. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s t u v : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {st : St}

namespace SavedPath

def region (a : Word) :=
  (0x50040 ≤ a.toNat ∧ a.toNat < 0x56700) ∨
  (0xffb300 ≤ a.toNat ∧ a.toNat < 0xffb3d0)

theorem retained (a : Word) (ha : region a) : Retained a := by
  unfold region at ha
  unfold Retained
  omega

structure Data (tree s : MachineState) : Prop where
  saved : ∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (tree.setPC 0x1018) s (SaveTop.source tree) i
  table : PathData.Table s

theorem Data.children (d : Data tree s) : HT3.Children s := by
  intro i lo hi
  exact (d.saved i lo (by omega)).links hi

theorem Data.transfer (d : Data tree s)
    (keep : ∀ a, region a → t.getMem a = s.getMem a) : Data tree t :=
  ⟨fun i lo hi => saved_preserve lo hi (d.saved i lo hi)
      (fun a l h => keep a (.inl ⟨l,h⟩)),
    d.table.transfer (fun a l h => keep a (.inr ⟨l,h⟩))⟩

def projection (tree : MachineState) : Projection := fun m =>
  ∃ s, Data tree s ∧ ∀ a : {p : Word // Outside p}, region a.val → m a = s.getMem a.val

theorem stable (tree : MachineState) : Stable (projection tree) region := by
  refine ⟨retained,?_⟩
  rintro m m' ⟨s,d,eq⟩ frame
  exact ⟨s,d,fun a ha => (frame a ha).trans (eq a ha)⟩

theorem projected : projection tree (Bitmap.mem s) ↔ Data tree s := by
  constructor
  · rintro ⟨t,d,same⟩
    exact d.transfer fun a ha => same ⟨a,(retained a ha).outside⟩ ha
  · exact fun d => ⟨s,d,fun _ _ => rfl⟩

end SavedPath

/-- From the successful tree return, including the count workspace,
seed packet and header reload, preserving all 822 selected records. -/
theorem Chosen.execute_saved {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark tree) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h mark (withMemory z h (SavedPath.projection tree)) (2^25) 26 ([],fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u,j,c,hj,hc,run,_,saved,counted⟩ := d.run_counts
  obtain ⟨v,frame,live,cost⟩ := counted.execute_high (BeforeSeed.initial input) h
  have data : SavedPath.Data tree u :=
    ⟨saved, (PathData.loaded input).transfer
      fun a lo _ => counted.frame a (.inr (.inr (by omega)))⟩
  have moved : SavedPath.Data tree v := by
    apply data.transfer
    intro a ha
    unfold SavedPath.region at ha
    exact frame a (by omega)
  refine ⟨v,3647+j,c+3776,by omega,by omega,
    live.add_memory (SavedPath.projected.mpr moved),fun fuel => ?_⟩
  rw [← Nat.add_assoc,run.execute,evalWithAnswerFn_map,cost,charge_charge]

theorem AttachedEntry.saved (hit : AttachedEntry entry h s u n k a p)
    (d : SavedPath.Data tree s) : SavedPath.Data tree u := by
  apply d.transfer
  intro x hx
  rcases hx with b|b
  · exact hit.heap_frame x (by omega) (by omega)
  · exact hit.keep x (.inl (.inr (by omega)))

theorem HT3.Output.saved {r : Nat} (out : HT3.Output r u v)
    (d : SavedPath.Data tree u) : SavedPath.Data tree v := by
  apply d.transfer
  intro x hx
  rcases hx with b|b
  · apply out.frame
    refine ⟨.inl (by omega),?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd b (by decide)
  · exact out.keep x (.inl (.inr (by omega)))

theorem Live.saved_to_ht2
    (live : Live entry h mark (withMemory entry h (SavedPath.projection tree)) (n+1) (k+1) st s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u v steps cycles, Steps image t steps cycles v ∧ steps ≤ 5833 ∧ cycles ≤ 6058 ∧
      AttachedEntry entry h s u n k a p ∧ HT3.Output p.2.2.2.val u v ∧
      SavedPath.Data tree u ∧ SavedPath.Data tree v ∧
      (∀ x, RetryWord x ∨ Bitmap.Region x → v.getMem x = s.getMem x) := by
  have d : SavedPath.Data tree s := SavedPath.projected.mp live.tables.2
  obtain ⟨u,v,j,c,go,lim,cost,hit,out,keep⟩ := live.to_ht2 select pay d.children d.table.top
  have saved := hit.saved d
  exact ⟨u,v,j,c,go,lim,cost,hit,out,saved,out.saved saved,keep⟩

#print axioms SavedPath.stable
#print axioms Chosen.execute_saved
#print axioms Live.saved_to_ht2
end Alias29.U2752.Signer.Scan
