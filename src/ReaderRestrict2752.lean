import ReaderChainU2752

/-!
# The chain placement on a finite domain (VacuityAudit7_2752.md §2.3, piece 5)

`Query` is infinite, so `Sched.sum_placeUpTo` cannot be applied to `allSched sk` directly.  Every
classified cell lies in a finite domain `Dm` (for the 2,752 chain classes, any `Dm ⊇ Bank.book`,
such as `runDomain2752 a` by `book_sub`).

* `restrict s Dm hD pt bg`: the schedule on `↥Dm`.  A table `x : ↥Dm → α` is read through its
  extension `ext Dm bg x` by `bg` off `Dm`; `pt` is a filler cell for steps past `n`.
* `ext_place`: placement commutes with the extension,
  `ext (restrict.placeUpTo m x) = s.placeUpTo m (ext x)`.
* `sum_place_ext`: sums over `↥Dm → α` are invariant, which is the uniform law on the finite domain,
  with `bg` outside.
* `allSchedDm`, `allSchedDm_law`: the 2,752 instance.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Restrict
open Uniform2752.Reader.Place Uniform2752.Reader.Schedule

section generic
variable {D α : Type} [DecidableEq D] (s : Sched D α) (Dm : Finset D)
  (hD : ∀ d, (s.cls d).isSome → d ∈ Dm) (pt : ↥Dm) (bg : D → α)

/-- A table on `Dm`, extended by `bg`. -/
def ext (x : ↥Dm → α) : D → α := fun d => if h : d ∈ Dm then x ⟨d, h⟩ else bg d

theorem ext_in (x : ↥Dm → α) {d : D} (h : d ∈ Dm) : ext Dm bg x d = x ⟨d, h⟩ := dif_pos h

theorem ext_out (x : ↥Dm → α) {d : D} (h : d ∉ Dm) : ext Dm bg x d = bg d := dif_neg h

include hD in
theorem mem_of_cls {d : D} {k : ℕ} (h : s.cls d = some k) : d ∈ Dm := hD d (by rw [h]; rfl)

/-- The schedule on the finite domain. -/
def restrict : Sched ↥Dm α where
  n := s.n
  cls d := s.cls d.1
  d0 k := if hk : k < s.n then ⟨s.d0 k, mem_of_cls s Dm hD (s.hd0 k hk)⟩ else pt
  hd0 k hk := by
    simp only [dif_pos hk]
    exact s.hd0 k hk
  tp k x := if hk : k < s.n then ⟨s.tp k (ext Dm bg x), mem_of_cls s Dm hD (s.htp k hk _)⟩ else pt
  htp k hk x := by
    simp only [dif_pos hk]
    exact s.htp k hk _
  reads k hk x x' hx := by
    simp only [dif_pos hk]
    apply Subtype.ext
    apply s.reads k hk
    intro d hd
    by_cases h : d ∈ Dm
    · rw [ext_in Dm bg x h, ext_in Dm bg x' h]
      exact hx ⟨d, h⟩ hd
    · rw [ext_out Dm bg x h, ext_out Dm bg x' h]

theorem swap_val (a b c : ↥Dm) : (Equiv.swap a b c).1 = Equiv.swap a.1 b.1 c.1 := by
  by_cases h1 : c = a
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases h2 : c = b
  · subst h2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
    (fun e => h1 (Subtype.ext e)) (fun e => h2 (Subtype.ext e))]

theorem ext_step (m : ℕ) (X : ↥Dm → α) :
    ext Dm bg (((restrict s Dm hD pt bg).step m).equiv X) = (s.step m).equiv (ext Dm bg X) := by
  funext d
  by_cases hm : m < s.n
  · have e : (restrict s Dm hD pt bg).step m = swapStep ((restrict s Dm hD pt bg).S m)
        ((restrict s Dm hD pt bg).R m) ((restrict s Dm hD pt bg).disj m)
        ((restrict s Dm hD pt bg).d0 m) ((restrict s Dm hD pt bg).hd0 m hm)
        ((restrict s Dm hD pt bg).tp m) ((restrict s Dm hD pt bg).htp m hm)
        ((restrict s Dm hD pt bg).reads m hm) := dif_pos hm
    have e' : s.step m = swapStep (s.S m) (s.R m) (s.disj m) (s.d0 m) (s.hd0 m hm) (s.tp m)
        (s.htp m hm) (s.reads m hm) := dif_pos hm
    have htp : ((restrict s Dm hD pt bg).tp m X).1 = s.tp m (ext Dm bg X) := by
      simp only [restrict, dif_pos hm]
    have hd0 : ((restrict s Dm hD pt bg).d0 m).1 = s.d0 m := by
      simp only [restrict, dif_pos hm]
    rw [e, e']
    change ext Dm bg (fun c => X (Equiv.swap ((restrict s Dm hD pt bg).tp m X)
        ((restrict s Dm hD pt bg).d0 m) c)) d =
      ext Dm bg X (Equiv.swap (s.tp m (ext Dm bg X)) (s.d0 m) d)
    rw [← htp, ← hd0]
    by_cases h : d ∈ Dm
    · have hs : Equiv.swap ((restrict s Dm hD pt bg).tp m X).1
          ((restrict s Dm hD pt bg).d0 m).1 d =
          (Equiv.swap ((restrict s Dm hD pt bg).tp m X) ((restrict s Dm hD pt bg).d0 m)
            ⟨d, h⟩).1 := (swap_val Dm _ _ ⟨d, h⟩).symm
      rw [ext_in Dm bg _ h, hs, ext_in Dm bg X (Subtype.property _)]
    · have na : d ≠ ((restrict s Dm hD pt bg).tp m X).1 := fun e =>
        h (e ▸ ((restrict s Dm hD pt bg).tp m X).2)
      have nb : d ≠ ((restrict s Dm hD pt bg).d0 m).1 := fun e =>
        h (e ▸ ((restrict s Dm hD pt bg).d0 m).2)
      rw [ext_out Dm bg _ h, Equiv.swap_apply_of_ne_of_ne na nb, ext_out Dm bg X h]
  · have e : (restrict s Dm hD pt bg).step m = Sched.idStep := dif_neg hm
    have e' : s.step m = Sched.idStep := dif_neg hm
    rw [e, e']
    rfl

/-- Placement commutes with the extension by `bg`. -/
theorem ext_place (m : ℕ) (x : ↥Dm → α) :
    ext Dm bg ((restrict s Dm hD pt bg).placeUpTo m x) = s.placeUpTo m (ext Dm bg x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Sched.placeUpTo_succ, Sched.placeUpTo_succ, ext_step, ih]

include hD pt in
/-- The uniform law on the finite domain: sums over tables on `Dm` are invariant. -/
theorem sum_place_ext {β : Type} [AddCommMonoid β] [Fintype α] [DecidableEq α] (m : ℕ)
    (f : (D → α) → β) :
    ∑ x : ↥Dm → α, f (s.placeUpTo m (ext Dm bg x)) = ∑ x : ↥Dm → α, f (ext Dm bg x) := by
  calc ∑ x : ↥Dm → α, f (s.placeUpTo m (ext Dm bg x))
      = ∑ x : ↥Dm → α, f (ext Dm bg ((restrict s Dm hD pt bg).placeUpTo m x)) :=
        Finset.sum_congr rfl fun x _ => by rw [ext_place]
    _ = ∑ x : ↥Dm → α, f (ext Dm bg x) :=
        (restrict s Dm hD pt bg).sum_placeUpTo m fun x => f (ext Dm bg x)
end generic

section chains
open ShrincsGolf
open Uniform2752.Reader.PlaceLayers (allSched allSched_cls)

/-- Every chain-classified cell lies in any domain containing the one-block book. -/
theorem chain_in (sk : SecretKey) (Dm : Finset Query) (hb : Alias29.U2754.Images.Bank.book ⊆ Dm) :
    ∀ q, ((allSched sk).cls q).isSome → q ∈ Dm := by
  intro q h
  rw [allSched_cls] at h
  obtain ⟨l, t, lf, c, st, e⟩ := Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.cls_kind h
  exact hb (Alias29.U2754.Images.Bank.included
    (Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.chain_shape e).1)

/-- The 2,752 chain placement on a finite domain. -/
noncomputable def allSchedDm (sk : SecretKey) (Dm : Finset Query)
    (hb : Alias29.U2754.Images.Bank.book ⊆ Dm) (pt : ↥Dm) (bg : Query → BitVec 256) :
    Sched ↥Dm (BitVec 256) :=
  restrict (allSched sk) Dm (chain_in sk Dm hb) pt bg

/-- The uniform law for the 2,752 chain placement on a finite domain. -/
theorem allSchedDm_law {β : Type} [AddCommMonoid β] (sk : SecretKey) (Dm : Finset Query)
    (hb : Alias29.U2754.Images.Bank.book ⊆ Dm) (pt : ↥Dm) (bg : Query → BitVec 256) (m : ℕ)
    (f : (Query → BitVec 256) → β) :
    ∑ x : ↥Dm → BitVec 256, f ((allSched sk).placeUpTo m (ext Dm bg x)) =
      ∑ x : ↥Dm → BitVec 256, f (ext Dm bg x) :=
  sum_place_ext (allSched sk) Dm (chain_in sk Dm hb) pt bg m f

theorem allSchedDm_place (sk : SecretKey) (Dm : Finset Query)
    (hb : Alias29.U2754.Images.Bank.book ⊆ Dm) (pt : ↥Dm) (bg : Query → BitVec 256) (m : ℕ)
    (x : ↥Dm → BitVec 256) :
    ext Dm bg ((allSchedDm sk Dm hb pt bg).placeUpTo m x) = (allSched sk).placeUpTo m (ext Dm bg x) :=
  ext_place (allSched sk) Dm (chain_in sk Dm hb) pt bg m x
end chains

#print axioms ext_place
#print axioms sum_place_ext
#print axioms allSchedDm_law
end Uniform2752.Reader.Restrict
