import SignLogCapMomentLiveReplay2752
import SignLogCapMomentFirstPrice2752
import SignLogCapMomentSkipStep2752

/-! LiveReplayTables2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2752.Digest (acceptance)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2752.PhysSheet (mStrat)

def OnLive (q : ℕ → Level → K D → D) : Prop :=
  ∀ i j c g, kap sk top m tree0 mark0 i g = c →
    liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
    (q i j c : Query) = scanQuery sub sk i ((m,g) : Sample D)

theorem live_keys (i : ℕ) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (hex : ∃ g, liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j) :
    ∃ q, OnLive sk (Top.root Top.scanFull sk) m tree0 mark0 q := by
  obtain ⟨g,hl⟩ := hex
  let top := (Top.root Top.scanFull sk)
  have cov := covered_of_run sk m cover
  have mem : scanQuery sub sk i ((m,g) : Sample D) ∈ D :=
    live_coordinate sk top m tree0 mark0 cov hl (closed_at_limit sk done m g)
  have chooseKey : ∀ k l (c : K D), ∃ q : D, ∀ h,
      kap sk top m tree0 mark0 k h = c → liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) k ((m, h) : Sample D) = some l →
        (q : Query) = scanQuery sub sk k ((m,h) : Sample D) := by
    intro k l c
    by_cases found : ∃ h, kap sk top m tree0 mark0 k h = c ∧
        liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) k ((m, h) : Sample D) = some l
    · obtain ⟨u,e,live⟩ := found
      refine ⟨⟨_,live_coordinate sk top m tree0 mark0 cov live
        (closed_at_limit sk done m u)⟩,?_⟩
      intro h f _
      exact scanQuery_class (e.trans f.symm)
    · exact ⟨⟨_,mem⟩,fun h e l' => (found ⟨h,e,l'⟩).elim⟩
  exact ⟨fun k l c => (chooseKey k l c).choose,fun k l c => (chooseKey k l c).choose_spec⟩

def LiveCutUnread (i : ℕ) (j : Level) : Prop :=
  let top := Top.root Top.scanFull sk
  ∀ g : D → BitVec 256,
    liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,g) : Sample D) = some j →
    scanQuery sub sk i ((m,g) : Sample D) ∉ callsG sk m g (cutT sk top m tree0 mark0 i g)

theorem live_class_update_of_unread (i : ℕ) (j : Level)
    (unread : LiveCutUnread sk m tree0 mark0 i j)
    (q : ℕ → Level → K D → D) (valid : OnLive sk (Top.root Top.scanFull sk) m tree0 mark0 q)
    (c : K D) (hex : ∃ g, kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧ liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j)
    (h : D → BitVec 256) (a : BitVec 256) :
    kap sk (Top.root Top.scanFull sk) m tree0 mark0 i h = c ↔
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i (Function.update h (q i j c) a) = c := by
  let top := Top.root Top.scanFull sk
  obtain ⟨g,rfl,live⟩ := hex
  let C := kap sk top m tree0 mark0 i
  let r := q i j (C g)
  have forward (u : D → BitVec 256) (eq : C u = C g) (b : BitVec 256) :
      C (Function.update u r b) = C g := by
    have reached : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i
        ((m,u) : Sample D) = some j := (liveAt_class eq).trans live
    have key : (r : Query) = scanQuery sub sk i ((m,u) : Sample D) :=
      valid i j (C g) u eq reached
    refine (kap_update sk top m tree0 mark0 r key ?_ ?_ b).trans eq
    · rw [key]
      exact unread u reached
    · rw [key]
      exact hkey_of_tree sk (Top.root_scanFull_tree sk) m i u
  change C h = C g ↔ C (Function.update h r a) = C g
  refine ⟨fun eq => forward h eq a,?_⟩
  intro eq
  have back := forward _ eq (h r)
  rw [Function.update_idem,Function.update_eq_self] at back
  exact back

theorem live_class_update (i : ℕ) (j : Level)
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (q : ℕ → Level → K D → D) (valid : OnLive sk (Top.root Top.scanFull sk) m tree0 mark0 q)
    (c : K D) (hex : ∃ g, kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧ liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j)
    (h : D → BitVec 256) (a : BitVec 256) :
    kap sk (Top.root Top.scanFull sk) m tree0 mark0 i h = c ↔
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i (Function.update h (q i j c) a) = c := by
  exact live_class_update_of_unread sk m tree0 mark0 i j
    (fun g live => hunread_of_gaps (entry g live) (step g live) live) q valid c hex h a

#print axioms live_keys
#print axioms live_class_update
#print axioms live_class_update_of_unread

end FreshCut
end
end Alias29.U2752.LogCap.Price
