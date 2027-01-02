import Uniform2752KeygenPath

/-!
`KeygenPath.Front` split into a launch and a middle.

* `LaunchAt m₀ B₀ X₀ H sk launch`: a SimRun from the keygen initial state that returns its reached
  state, which meets the handoff predicate `H`, within the block and cycle allowances.
* `MiddleAt mM BM XM H m₂ B₂ X₂ rootAux`: from every state meeting `H`, some SimRun that returns
  its reached state, within allowances, at which `TailAt m₂ B₂ X₂ rootAux` holds.
* `front_of_launch_middle`: the two give `Front` for `launch >>= middleOf …`, where
  `middleOf s` is the middle chosen at `s`.

`H` is a parameter. It must be a property of the machine state alone, not of a hash function,
since SimRun posts range over every possible result. `HT3.Launch.Loaded .keygen h …` (at pc
`seek .keygen = 0x137c`) depends on `h`, so it is not such an `H` as it stands.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- The launch: from the keygen initial state to a handoff state. -/
def LaunchAt (m₀ B₀ X₀ : Nat) (H : MachineState → Prop) (sk : SecretKey)
    (launch : OracleComp HashSpec MachineState) : Prop :=
  SimRun (images2752.image .keygen) (initialState images2752 .keygen sk) launch m₀ (fun t a c =>
    a = t ∧ c.blocks ≤ B₀ ∧ c.cycles ≤ 130 * c.blocks + X₀ ∧ H t)

/-- One middle run from a handoff state `s` to a tail state. -/
def MiddleFrom (mM BM XM m₂ B₂ X₂ rootAux : Nat) (s : MachineState)
    (mid : OracleComp HashSpec MachineState) : Prop :=
  SimRun (images2752.image .keygen) s mid mM (fun t a c =>
    a = t ∧ c.blocks ≤ BM ∧ c.cycles ≤ 130 * c.blocks + XM ∧ TailAt m₂ B₂ X₂ rootAux t)

/-- **The middle obligation.** From every handoff state, a middle run to a tail state. -/
def MiddleAt (mM BM XM : Nat) (H : MachineState → Prop) (m₂ B₂ X₂ rootAux : Nat) : Prop :=
  ∀ s, H s → ∃ mid, MiddleFrom mM BM XM m₂ B₂ X₂ rootAux s mid

open Classical in
/-- The chosen middle run at `s`, or `pure s` where there is none. -/
noncomputable def middleOf (mM BM XM m₂ B₂ X₂ rootAux : Nat) (s : MachineState) :
    OracleComp HashSpec MachineState :=
  if hs : ∃ mid, MiddleFrom mM BM XM m₂ B₂ X₂ rootAux s mid then Classical.choose hs else pure s

theorem front_of_launch_middle {m₀ B₀ X₀ mM BM XM m₂ B₂ X₂ rootAux : Nat}
    {H : MachineState → Prop} {sk : SecretKey} {launch : OracleComp HashSpec MachineState}
    (l : LaunchAt m₀ B₀ X₀ H sk launch) (mid : MiddleAt mM BM XM H m₂ B₂ X₂ rootAux) :
    Front (m₀ + mM) (B₀ + BM) (X₀ + XM) m₂ B₂ X₂ rootAux sk
      (launch >>= middleOf mM BM XM m₂ B₂ X₂ rootAux) := by
  refine (SimRun.bind (P₂ := fun _ _ _ u b c => b = u ∧ c.blocks ≤ BM ∧
      c.cycles ≤ 130 * c.blocks + XM ∧ TailAt m₂ B₂ X₂ rootAux u) l ?_).conseq le_rfl ?_
  · rintro t a c ⟨rfl, _, _, ht⟩ _
    have hs := mid a ht
    show SimRun _ a (middleOf mM BM XM m₂ B₂ X₂ rootAux a) mM _
    rw [middleOf, dif_pos hs]
    exact Classical.choose_spec hs
  · rintro u b c ⟨t, a, c₁, c₂, ⟨_, b1, y1, _⟩, _, ⟨e, b2, y2, tail⟩, _, rfl⟩ _
    refine ⟨e, ?_, ?_, tail⟩
    · show c₁.blocks + c₂.blocks ≤ B₀ + BM
      omega
    · show c₁.cycles + c₂.cycles ≤ 130 * (c₁.blocks + c₂.blocks) + (X₀ + XM)
      omega

end Alias29.U2752.KeygenPath
