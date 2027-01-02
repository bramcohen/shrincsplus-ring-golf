import SignLogCapMomentPaidInitialTrace2752
import SignLogCapMomentPaidHTPassPadding2752
import SignLogCapMomentTail2752

/-! The actual first-stop window before the shared tail at the last level.
See docs/reduction/SharedPaidPrefixStop2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan (reply)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Following)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4500000

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

/-- At the last level, replay to a prefix stop while excluding every candidate
Ready for the next scan at the same level, including at the origin. -/
theorem last_shared_prefix_window {i : ℕ} {x : Sample D} {j : Level}
    (live : liveAt sub sk tree mark i x = some j) (last : j.val = 14)
    (shared : kindAt sub sk tree mark i x = .shared) (s : Fin 3) :
    let c := cutTime sub sk (readyOf sub sk tree mark) i x
    ∃ b, c ≤ b ∧ hitAt sk tree mark s i j.val x b ∧
      ∀ r, c ≤ r → r ≤ b → ¬ readyOf sub sk tree mark x (i+1) j.val (runState sub sk x r) := by
  intro c
  let entry := entryOf sub sk x
  let h := hashOf x
  let state := runState sub sk x
  let Quiet := fun r => ¬ readyOf sub sk tree mark x (i+1) 14 (state r)
  let Candidate := fun (l : Layer) => ∃ b, c ≤ b ∧ runOpen sub sk x b ∧
    (StageEnd entry (tree x) h (mark x) i 14 l (state b) ∨ (state b).pc = 0x136c) ∧
    ∀ r, c ≤ r → r ≤ b → Quiet r
  have start := trace_cut_ready sub sk (readyOf sub sk tree mark) i x j live
  have oa : runOpen sub sk x c := start.2.1
  have scan := fsAt_scanAt sub sk tree mark live
  rw [last] at scan
  obtain ⟨p,selected⟩ := shared_initial_select sk tree mark shared
  obtain ⟨decoded,u,request,tables,tail,_⟩ := selected_initial_trace (sk,x.1) rfl scan selected
  have call := LogCap.call scan
  have scanEnd : runAt sub sk x (c+13) =
      (evalWithAnswerFn h (execute image 13 (state c))).charge
        (runAt sub sk x c).cycles (runAt sub sk x c).compressions := by
    unfold runAt
    rw [evaluated_execute_split]
    exact if_pos oa
  have answered : runOpen sub sk x (c+13) ∧
      state (c+13) = reply (state c) (h (SaltWire.index entry h i)) := by
    change (runAt sub sk x (c+13)).exit = .unfinished ∧ (runAt sub sk x (c+13)).state = _
    rw [scanEnd, show 13 = 0+1+12 by decide, call.execute h 0]
    exact ⟨rfl,rfl⟩
  change TimedCalls h image (reply (state c) (h (SaltWire.index entry h i))) u [] at tail
  rw [← answered.2] at tail
  have empty : ∀ q ∈ ([] : List Query), q ∉ Set.range (SaltWire.message entry) := by simp
  obtain ⟨a,ca,openA,stateA,quietA⟩ := no_ready_through_overlapping_handoff sk tree mark
    answered.1 tail empty (ht_builder_padding request h entry)
  have base : ∀ r, c ≤ r → r ≤ a → Quiet r := by
    intro r cr ra
    by_cases same : r = c
    · subst r
      exact not_ready_succ start.2.2
    · exact quietA r (i+1) 14 (by omega) ra
  have initialRequest : Request extra (state c) decoded p (2^25-(i+1)) (26-(14+1)) .ht2 (state a) := by
    rw [stateA]
    exact request
  have initialTables : Tables (state a) := by rw [stateA]; exact tables
  have advance {l target : Layer} {v : ℕ} (cv : c ≤ v) (openV : runOpen sub sk x v)
      (rq : Request extra (state c) decoded p (2^25-(i+1)) (26-(14+1)) l (state v))
      (tb : Tables (state v)) (quietPrefix : ∀ r, c ≤ r → r ≤ v → Quiet r)
      (next : ∀ b, c ≤ b → runOpen sub sk x b →
        Following extra (state c) decoded p (2^25-(i+1)) (26-(14+1)) l (state b) →
        Tables (state b) → (∀ r, c ≤ r → r ≤ b → Quiet r) → Candidate target) : Candidate target := by
    obtain ⟨b,vb,openB,result,quietB⟩ := last_ht_request_stop_window sk tree mark openV scan rq tb
    have cb := cv.trans vb
    have both : ∀ r, c ≤ r → r ≤ b → Quiet r := by
      intro r cr rb
      by_cases rv : r ≤ v
      · exact quietPrefix r cr rv
      · exact quietB r (by omega) rb
    rcases result with ⟨following,tabs⟩ | rejected
    · exact next b cb openB following tabs both
    · exact ⟨b,cb,openB,.inr rejected,both⟩
  have finish (l : Layer) (b : ℕ) (cb : c ≤ b) (openB : runOpen sub sk x b)
      (following : Following extra (state c) decoded p (2^25-(i+1)) (26-(14+1)) l (state b))
      (tabs : Tables (state b)) (quiet : ∀ r, c ≤ r → r ≤ b → Quiet r) : Candidate l :=
    ⟨b,cb,openB,.inl ⟨_,state c,decoded,p,scan,selected,following,tabs⟩,quiet⟩
  have candidate : Candidate (layerOf s) := by
    have ca' : c ≤ a := by omega
    rcases s with ⟨_ | _ | _ | n, bound⟩
    · change Candidate .ht0
      refine advance ca' openA initialRequest initialTables base ?_
      intro b cb openB follow tabs quiet
      refine advance (l := .ht1) cb openB follow tabs quiet ?_
      intro t ct openT followT tabsT quietT
      exact advance (l := .ht0) ct openT followT tabsT quietT (finish .ht0)
    · change Candidate .ht1
      refine advance ca' openA initialRequest initialTables base ?_
      intro b cb openB follow tabs quiet
      exact advance (l := .ht1) cb openB follow tabs quiet (finish .ht1)
    · change Candidate .ht2
      exact advance ca' openA initialRequest initialTables base (finish .ht2)
    · omega
  obtain ⟨b,cb,openB,out,quiet⟩ := candidate
  refine ⟨b,cb,.inl ⟨openB,?_⟩,?_⟩
  · rcases out with phase | rejected
    · exact .inl (by simpa only [last] using phase)
    · have inactive : ¬ Active (i+1) (j.val+1) := by
        intro active
        have := active.1
        omega
      exact .inr (.inr (.inr ⟨inactive,rejected⟩))
  · intro r cr rb
    simpa only [last] using quiet r cr rb

/-- The minimum defining the prefix end lies inside the physical window. -/
theorem last_shared_prefix_no_ready {i : ℕ} {x : Sample D} {j : Level}
    (live : liveAt sub sk tree mark i x = some j) (last : j.val = 14)
    (shared : kindAt sub sk tree mark i x = .shared) (s : Fin 3) :
    ¬ readyOf sub sk tree mark x (i+1) j.val (runState sub sk x (prefTime sk tree mark s i x)) := by
  obtain ⟨b,cb,hit,quiet⟩ := last_shared_prefix_window sk tree mark live last shared s
  let c := cutTime sub sk (readyOf sub sk tree mark) i x
  have found : ∃ t, c ≤ t ∧ hitAt sk tree mark s i j.val x t := ⟨b,cb,hit⟩
  have atTime : prefTime sk tree mark s i x = Nat.find found := by
    unfold prefTime
    rw [live]
    exact dif_pos found
  rw [atTime]
  exact quiet _ (Nat.find_spec found).1 (Nat.find_min' found ⟨cb,hit⟩)

#print axioms last_shared_prefix_window
#print axioms last_shared_prefix_no_ready

end
end Alias29.U2752.LogCap.Price
