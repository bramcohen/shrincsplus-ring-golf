import SignLogCapMomentNativeUnreadState2752

/-! A next-unread oracle query has a physical state in the actual run. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open KeygenPath (selfRunUntil)
open Classical
noncomputable section
set_option autoImplicit false

theorem nextUnread_native_physical (im : Image) (stop : MachineState → Prop)
    (known : KnownAnswers) (h : Hash) (agree : known.Agrees h)
    (k : ℕ) (s : MachineState) (q : Query)
    (next : nextUnread known (selfRunUntil im stop k s) = some q) :
    ∃ u, firstUnreadNative im stop known k s = some (u,q) ∧
      ∃ j < k, (evalWithAnswerFn h (execute im j s)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute im j s)).state = u ∧
        Issued.QueryAt im q u ∧ ¬ stop u := by
  have mapped := firstUnreadNative_query im stop known k s
  rw [next] at mapped
  cases found : firstUnreadNative im stop known k s with
  | none => simp [found] at mapped
  | some pair =>
    obtain ⟨u,p⟩ := pair
    simp only [found,Option.map_some,Prod.snd] at mapped
    have same : p = q := Option.some.inj mapped
    subst p
    exact ⟨u,found,firstUnreadNative_physical im stop known h agree found⟩

#print axioms nextUnread_native_physical
end
end Alias29.U2752.LogCap.Price
