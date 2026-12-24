# Is the start-side close vacuous when s > B? (open question, not a verdict)

**Target.** This note concerns the few-time-signature price lines, which the 2,753 line and the 2,752 candidate both keep; no checklist item names it, and the Documents table of [CHECKLIST.md](CHECKLIST.md) gives its owner as [CARRIED_ARGUMENTS.md](CARRIED_ARGUMENTS.md) (section "Other notes kept in `docs/`"). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

## 1. Definitions (verbatim, `src/`)

`ready`, Uniform2754ChainRepairPhysicalFlow.lean:52-53
```lean
def ready (w : Contacts.Path) (s : ℕ) (D : Finset Seed) (c : Account) :=
  ∀ U ⊆ D,valid w s U c
```
`Account.valid`, Uniform2754ChainRepairPhysicalAccount.lean:23-26
```lean
def valid (w : Contacts.Path) (d : ℕ) (D : Finset Seed) : Account → Prop
  | ordinary (.pin _ _ _) => False
  | ordinary c => c.holds w d D
  | marked u M => u.date < d ∧ Stored play w D u.date u.grade M
```
`Credit.holds` for the center account, Uniform2754ChainRepairCredit.lean:39
```lean
  | center M => Sparse play blank S d M ∧ ∀ x∈S,(play x).site d=w.site d
```
`hot`: Credit.lean:27-28 (`| center _ => true`, every other credit gives `false`). Account.lean:32 has
`ordinary c => c.hot`, `marked _ _ => false`. So `hot = true` forces `C = ordinary (center M)`.

`goal`, Uniform2754ChainRepairPopulation.lean:42
```lean
def goal (B : ℕ) (t : Tape) := through t (backward t B (siteAt 0))
```
`siteAt`, Uniform2754HighSourceOrbitFirstRoleSilence.lean:82
```lean
def siteAt (z : ℤ) : Site := ⟨(z%2049).toNat,by omega⟩
```
Supporting definitions: `step`, Alias29Core.lean:1180 (not in the public tree) (`⟨(2*x.val+b.toNat)%2049, …⟩`); `bitAt`,
`motion`, `through`, `backward`, Uniform2754ChainRepairRewind.lean:16-21,35-36 (`backward a t` is
the inverse of `y ↦ motion a y t`); `right`, Rewind.lean:38-40: `(through a (backward a t x)).site t = x`.

How these enter `carrier_price` (Uniform2754HighLoadCarrierClose.lean, ClosePaid.lean):
* `Accounts.initial : ∀ i t l, ready (goal B t) s (S i l) (C i t l)` (ClosePaid.lean:55)
* `Accounts.hot : ∀ i t l, (C i t l).hot = H i l` with `H i := i` (ClosePaid.lean:56)
* `pool` (Close.lean:70): for every win `z` and first-contact roles `vs`,
  `seedsOf j z.1 vs l ∈ S (hotOf j s z.1 z.2 vs) l`. Here `hotOf` (Close.lean:53-54) is
  `fun l => live (play (seedsOf B b vs l)) (goal B (turnTape x)) s`. This feeds
  `fits_of_event'`'s `pool : ∀ j, seedsOf (B i) b vs j ∈ S i j` (FitsKey.lean:45).

## 2. Smallest instance (s > B)

`B = j = 5`, `s = 8` (`s % 4 = 0`, `B ≤ s`, `4 ≤ B ≤ 26`). The instance works for any `n ≥ 1`, any
`k`, and lane `l = 0`. Shape `i` is any hot vector with `i 0 = true`.

Target tapes: `t` with all bits `false`, and `t'` that differs only at `bitAt t' 5 = true`
(index `45-5 = 40`). By `right`, `(goal 5 t).site 5 = siteAt 0 = 0` for every tape. After that,
`site 8 = 4·b5 + 2·b6 + b7`, where `b_d = bitAt t d`. This gives
`(goal 5 t).site 8 = 0` and `(goal 5 t').site 8 = 4`.

Checked numerically in **Python**, by transcribing `step`/`bitAt`/`motion`/`backward`
(brute-force inverse)/`siteAt`/`goal` (`Uniform2754HighLoadCarrierVacuity.py`). Output:
`t: site@B 0, site@s 0` and `t': site@B 0, site@s 4`. It was not checked in Lean, because
`backward` goes through `Equiv.ofBijective`, so it is noncomputable and `#eval` does not apply.

Conflict: `hot` gives `C i t 0 = ordinary (center M_t)` for every `t`. `initial` at `U = {x}` then
needs `(play x).site 8 = (goal 5 t).site 8` for both `t` and `t'`, that is `= 0` and `= 4`. So
`S i 0 = ∅`. Then `pool` fails for any win `z` with `hotOf 5 8 z.1 z.2 vs 0 = true`, because its
seed must lie in `S i 0 = ∅`.

## 3. Scope

* **One hot lane** in **one win** is enough. Any shape with a hot lane needs an empty pool on that lane.
* **s = B escapes this clause.** `(goal B t).site B = siteAt 0` for every `t` (`right`; numerically
  constant `0` over 200 random tapes). The site condition is then satisfiable by seeds at
  `siteAt 0` on date `B`. The `Sparse play blank U B M` clause is still a real requirement, and I did not examine it.
* The close is vacuous only if some win in `wins k n j m` has a lane live at `s` (`hotOf … l = true`).
  I have not exhibited such a win. If no win ever has a lane live at `s > B`, all hot vectors are
  `false`. Cold lanes can use `ordinary fresh` (`holds = True`) and the conflict does not arise.

Confidence:
* `initial` + `hot` force an empty pool on a hot lane when `s > B`: **high**. This follows from the
  definitions and the numeric check.
* This makes `carrier_price` vacuous in practice: **medium**. It depends on wins with a lane live
  at `s` existing, which I did not verify.

## The fix and its configured limits

Accepted on 17 December: the tape-indexed carrier (`Uniform2754HighLoadCarrierTape{Renew,Chain,Paid,Bridge,Close}.lean`)
indexes the seed pools by tape, which removes the vacuity for s > B, and
`Uniform2754HighLoadCarrierSparse.lean` discharges the center accounts' Sparse bound at 2^46.

| File | maxHeartbeats | maxRecDepth |
|---|---:|---:|
| `Uniform2754HighLoadCarrierTapeRenew.lean` | 2,800,000 | 10,000 |
| `Uniform2754HighLoadCarrierTapeChain.lean` | 2,800,000 | 10,000 |
| `Uniform2754HighLoadCarrierTapePaid.lean` | 2,800,000 | 1,000,000 |
| `Uniform2754HighLoadCarrierTapeBridge.lean` | 2,800,000 | 10,000 |
| `Uniform2754HighLoadCarrierTapeClose.lean` | 2,800,000 | 10,000 |
| `Uniform2754HighLoadCarrierSparse.lean` | 2,800,000 | 1,000,000 |
| `Uniform2754HighLoadCarrierPin.lean` | 2,800,000 | 1,000,000 |
| `Uniform2754HighLoadCarrierPinPaid.lean` | 2,800,000 | 1,000,000 |

The 1,000,000 recursion depth in TapePaid and Sparse covers the deep but finite unfolding of
`live`, `goal` and `play` in the site-pool lemmas.
