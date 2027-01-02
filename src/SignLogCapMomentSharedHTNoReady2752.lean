import SignLogCapMomentSharedHTCap2752
import SignLogCapMomentPaidHTPassPadding2752

/-! No unchanged Ready at the installed reached HT stop.
See docs/reduction/SharedReachedHTNoReady2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Signer.Scan.Attached.Route (Request Following)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3)

/-- Once the physical HT request is reached, neither a successful handoff nor
a miss can give an unchanged-level Ready at the canonical first stop. -/
theorem last_shared_ht_no_ready {g : D → BitVec 256} {n : ℕ} (hn : n < s.val)
    (last : j.val = 14) :
    let x : Sample D := (m,g)
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    (n = 0 → StageEnd (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val
      (layerOfNat s.val) (runState sub sk x (e n g))) →
    (∀ k < n, PassC sk m i tree0 mark0 j Next k (e (k+1) g) (run g (e (k+1) g))) →
    ¬ readyOf sub sk tree mark x (i+1) j.val (runState sub sk x (e (n+1) g)) := by
  intro x tree mark run e0 Next stop e entry earlier ready
  have order : e n g ≤ e (n+1) g := Chain.stageEnd_mono run e0 stop g (Nat.le_succ _)
  have openAtRequest := runOpen_down sk order (ready_run_open sk tree mark ready)
  have state : StageEnd (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val
      (layerOfNat (s.val - n)) (runState sub sk x (e n g)) := by
    cases n with
    | zero => simpa only [Nat.sub_zero] using entry rfl
    | succ k =>
      have previous := earlier k (Nat.lt_succ_self _)
      have phase := (sharedNext_iff_stageEnd sk top m i r0 tree0 mark0 j s
        (g := g) (n := k) (by omega) _).mp previous.2.1
      simpa only [Nat.sub_sub] using phase
  obtain ⟨fs,old,decoded,p,scan,select,following,tables⟩ := state
  have scan14 : ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x) fs i 14 old := by
    simpa only [last] using scan
  have layerCases : s.val - n = 1 ∨ s.val - n = 2 := by have := s.isLt; omega
  have req : Request extra old decoded p (2^25-(i+1)) (26-(14+1))
      (layerOfNat (s.val - n - 1)) (runState sub sk x (e n g)) := by
    rcases layerCases with one | two
    · simpa [one, last, layerOfNat, Following] using following
    · simpa [two, last, layerOfNat, Following] using following
  obtain ⟨b,after,_,result,quiet⟩ := last_ht_request_stop_window sk tree mark
    openAtRequest scan14 req tables
  have hit : stop n b (run g b) := by
    by_cases op : openC b (run g b)
    · rcases result with ⟨next,tabs⟩ | rejected
      · have phase : StageEnd (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val
            (layerOfNat (s.val - n - 1)) (runState sub sk x b) :=
          ⟨fs,old,decoded,p,scan,select,by simpa only [last] using next,tabs⟩
        exact .inr (.inl ((sharedNext_iff_stageEnd sk top m i r0 tree0 mark0 j s hn _).mpr phase))
      · have inactive : ¬ Active (i+1) (j.val+1) := by
          intro active
          have := active.1
          omega
        exact .inr (.inr ((readyC_iff sk top m i r0 tree0 mark0 j g _).mpr
          (.inr (.inr ⟨inactive,rejected⟩))))
    · exact .inl op
  have before : e (n+1) g ≤ b := by
    by_contra h
    exact (Chain.firstAfter_min (run := run) (P := stop n) after (Nat.lt_of_not_ge h)) hit
  exact quiet _ order before (by simpa only [last] using ready)

#print axioms last_shared_ht_no_ready

end
end Alias29.U2752.LogCap.Price
