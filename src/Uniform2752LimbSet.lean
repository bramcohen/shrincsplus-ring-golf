import Uniform2752NetworkClash

/-! The limb-clash lemma for an arbitrary set `L` of bit positions of the 256-bit answers.
The address map `seen` may depend on every bit outside `L` (of all the answers), so the lemma
does not say where the limb sits. `card L = 183` gives `l = 119`, `card L = 184` gives `l = 120`
(`Limb l = Fin (2^64) × Fin (2^l)`).  Draft, not compiled. -/

namespace Uniform2752.NetworkClash
open ShrincsGolfCandidate.Match Uniform2752.Clash Finset
set_option autoImplicit false

/-- Values of the bits in `L`, and of the bits outside `L`. -/
abbrev LBits (L : Finset (Fin 256)) := L → Bool
abbrev OutBits (L : Finset (Fin 256)) := {i : Fin 256 // i ∉ L} → Bool

/-- The word as a number below `2^256` (`BitVec.toFin` and `BitVec.ofFin`, both directions `rfl`). -/
def wordEquiv : BitVec 256 ≃ Fin (2^256) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of a word with its 256 bits: the base-two digits of the number
(`finFunctionFinEquiv`: position `i` has weight `2^i`), so the bit at position `i` is bit `i` of
the word counted from the least significant bit. The lemma below holds for any bijection. -/
noncomputable def bitsEquiv : BitVec 256 ≃ (Fin 256 → Bool) :=
  wordEquiv.trans (finFunctionFinEquiv.symm.trans
    ((Equiv.refl (Fin 256)).arrowCongr finTwoEquiv))

/-- Split a word along `L`. -/
noncomputable def splitBits (L : Finset (Fin 256)) : BitVec 256 ≃ OutBits L × LBits L :=
  bitsEquiv.trans ((Equiv.piEquivPiSubtypeProd (fun i : Fin 256 => i ∈ L) (fun _ => Bool)).trans
    (Equiv.prodComm _ _))

/-- Split a table of answers: all outside bits form the prefix, the `L`-bits are the random part. -/
noncomputable def splitTable (L : Finset (Fin 256)) (γ : Type) :
    (γ → BitVec 256) ≃ (γ → OutBits L) × (γ → LBits L) :=
  ((Equiv.refl γ).arrowCongr (splitBits L)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

/-- The `L`-bits as a `Limb l`, when `card L = 64 + l`. -/
noncomputable def limbEquiv (L : Finset (Fin 256)) (l : ℕ) (h : L.card = 64 + l) :
    LBits L ≃ Limb l :=
  (Fintype.equivFinOfCardEq (n := 2^64 * 2^l)
    (by simp only [LBits, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h, pow_add])).trans
    finProdFinEquiv.symm

/-- One join, with the limb at the bit set `L`: the prefix `P` (it contains all the bits outside
`L`, and anything else independent of the `L`-bits) fixes the addresses `seen`. -/
structure JoinClashL (Ω : Type) (L : Finset (Fin 256)) where
  γ : Type
  P : Type
  I : Type
  [fγ : Fintype γ]
  [dγ : DecidableEq γ]
  [fP : Fintype P]
  [nP : Nonempty P]
  [fI : Fintype I]
  split : Ω ≃ P × (γ → LBits L)
  seen : P → I → γ
  small : Fintype.card I ≤ 10988

namespace JoinClashL
variable {Ω : Type} [Fintype Ω] {L : Finset (Fin 256)}

/-- Two different addresses of the join have the same `L`-bits (exact equality). -/
def clash (j : JoinClashL Ω L) (o : Ω) : Prop :=
  ∃ x y : j.I, j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    (j.split o).2 (j.seen (j.split o).1 y) = (j.split o).2 (j.seen (j.split o).1 x)

/-- The same join as a `JoinClash`, with the `L`-bits read as a limb. -/
noncomputable def toJoinClash (j : JoinClashL Ω L) {l : ℕ} (h : L.card = 64 + l) :
    JoinClash Ω l :=
  letI := j.fγ
  { γ := j.γ, P := j.P, I := j.I
    fγ := j.fγ, dγ := j.dγ, fP := j.fP, nP := j.nP, fI := j.fI
    split := j.split.trans (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.refl j.γ).arrowCongr (limbEquiv L l h)))
    seen := j.seen
    small := j.small }

theorem clash_imp (j : JoinClashL Ω L) {l : ℕ} (h : L.card = 64 + l) (o : Ω) :
    j.clash o → (j.toJoinClash h).clash o := by
  rintro ⟨x, y, hne, heq⟩
  refine ⟨x, y, hne, ?_⟩
  show limb _ _ (limbEquiv L l h ((j.split o).2 (j.seen (j.split o).1 y))) =
    limb _ _ (limbEquiv L l h ((j.split o).2 (j.seen (j.split o).1 x)))
  first | rw [heq] | rw [← heq]

/-- Collision bound for `card L = 183` (`l = 119`) or `card L = 184` (`l = 120`):
at most `2^-96` for the whole join, wherever the bits `L` sit. -/
theorem collision (j : JoinClashL Ω L) (hL : L.card = 183 ∨ L.card = 184) :
    pr j.clash ≤ 1 / 2^96 := by
  have hl : ∃ l, L.card = 64 + l ∧ (l = 119 ∨ l = 120) := by
    rcases hL with h | h
    · exact ⟨119, by omega, Or.inl rfl⟩
    · exact ⟨120, by omega, Or.inr rfl⟩
  obtain ⟨l, h, hl⟩ := hl
  exact (pr_mono (clash_imp j h)).trans ((j.toJoinClash h).collision hl)

/-- The usual shape: the sample space is the table `γ → BitVec 256` itself, and the addresses
depend on the bits outside `L` of all its answers. -/
noncomputable def ofTable (L : Finset (Fin 256))
    (γ : Type) [Fintype γ] [DecidableEq γ] (I : Type) [Fintype I]
    (seen : (γ → OutBits L) → I → γ) (small : Fintype.card I ≤ 10988) :
    JoinClashL (γ → BitVec 256) L where
  γ := γ
  P := γ → OutBits L
  I := I
  split := splitTable L γ
  seen := seen
  small := small

end JoinClashL

section Network
variable {Ω : Type} [Fintype Ω]

/-- The clash event of a family of joins with possibly different bit sets. -/
def clashL {J : Type} {L : J → Finset (Fin 256)} (joins : (a : J) → JoinClashL Ω (L a))
    (o : Ω) : Prop := ∃ a, (joins a).clash o

/-- Union bound: at most `1023` joins, each with `card (L a) ∈ {183, 184}`. -/
theorem network_collisionL {J : Type} [Fintype J] (hJ : Fintype.card J ≤ 1023)
    {L : J → Finset (Fin 256)} (hL : ∀ a, (L a).card = 183 ∨ (L a).card = 184)
    (joins : (a : J) → JoinClashL Ω (L a)) : pr (clashL joins) ≤ 1 / 2^86 := by
  have h := pr_exists univ (fun a => (joins a).clash) (1 / 2^96)
    fun a _ => (joins a).collision (hL a)
  simp only [mem_univ, true_and, card_univ] at h
  refine h.trans ?_
  have c : (Fintype.card J : ℝ) ≤ 1023 := by exact_mod_cast hJ
  calc (Fintype.card J : ℝ) * (1 / 2^96) ≤ 1023 * (1 / 2^96) := by gcongr
    _ ≤ 1 / 2^86 := by norm_num

end Network

#print axioms JoinClashL.collision
#print axioms network_collisionL
end Uniform2752.NetworkClash
