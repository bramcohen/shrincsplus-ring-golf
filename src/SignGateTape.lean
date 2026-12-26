import Uniform2752PaidBridge

/-! The finite paid tape reads the same answer even when the outside
hash is arbitrary. This only uses the current index and separation of
the seed. Future reads by a selected visit are a separate obligation. -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
attribute [local irreducible] seed index msg stream message

variable {s : MachineState} {m : Message} {n : Nat}

theorem overlay_current (loaded : Loaded s m) (y : Hash) (hn : n < 2^25)
    (w : Fin (2^25) → BitVec 256) :
    let h := overlay s y n w
    h (msg (nonce (baseOf s h) (2^25) n) m) = w (Refresh.pos (2^25) n) := by
  have len : 2^25 ≤ 2^64 := by decide
  have no : ¬ ∃ i : Fin (2^25), i.val < 2^25 - n ∧ seed s = index s y i.val := by
    rintro ⟨i,_,e⟩
    rw [index, stream_index len s (y (seed s)) i] at e
    exact seed_ne s _ e.symm
  have base : baseOf s (overlay s y n w) = baseOf s y := by
    unfold baseOf
    rw [overlay, dif_neg no]
  let j := Refresh.pos (2^25) n
  have yes : ∃ i : Fin (2^25), i.val < 2^25 - n ∧ index s y j.val = index s y i.val :=
    ⟨j, by simp only [j, Refresh.pos]; omega, rfl⟩
  have equal : j = yes.choose := by
    apply stream_injective len s (y (seed s))
    simpa only [index] using yes.choose_spec.2
  dsimp only
  rw [base, nonce_index loaded len y n hn]
  change overlay s y n w (index s y j.val) = w j
  rw [overlay, dif_pos yes]
  exact congrArg w equal.symm

private theorem skip_current {P Out : Type} (j : Loop.Job P Out)
    (m : Message) (base : Salt) (h : Hash) (fs : Loop.History P)
    (miss : j.select fs (h (msg (nonce base (2^25) n) m)) = none) :
    Loop.step j m base (2^25) h n fs = .skip fs := by
  rw [Loop.step, miss]

private theorem skip_charge (T : Tariff) (mark : Digest.Mark)
    (fs : Loop.History Digest.Place) (a : BitVec 256) (miss : Digest.select mark fs a = none) :
    T.charge mark fs a = T.skip := by rw [Tariff.charge, miss]

/-- Unmarked draws and marks excluded by history both keep the same
history, update the tape and pay exactly the skip fee. -/
theorem bridge_skip {Out : Type} (loaded : Loaded s m) (T : Tariff) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (y : Hash) (hn : n < 2^25) (k : Nat) (st : St) (a : BitVec 256)
    (miss : Digest.select mark st.1 a = none) :
    let p := bridge2 T mark visit m s y
    p.charge n k st a = T.skip ∧
    p.visit n k st a = .skip (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) := by
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let h := overlay s y n w
  have here : h (msg (nonce (baseOf s h) (2^25) n) m) = a :=
    (overlay_current loaded y hn w).trans (Function.update_self _ _ _)
  have next := skip_current (n := n) (job mark visit) m (baseOf s h) h st.1
    (by rw [here]; exact miss)
  exact ⟨skip_charge T mark st.1 a miss, congrArg (lift w) next⟩

#print axioms overlay_current
#print axioms bridge_skip
end
end Uniform2752.GiveUp
