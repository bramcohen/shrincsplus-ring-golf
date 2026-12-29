# R9 Physical Witnesses and Population Residual Bounds at 2,752 Bytes

Math and Lean companion note for the five R9 Lean modules at $K = 5713$, $T = 75723$
(`2,752`-byte wire):

- [`src/ReaderResidual2752.lean`](../../src/ReaderResidual2752.lean)
- [`src/ReaderBytes2752.lean`](../../src/ReaderBytes2752.lean)
- [`src/ReaderIssueLog2752.lean`](../../src/ReaderIssueLog2752.lean)
- [`src/ReaderLastWriter2752.lean`](../../src/ReaderLastWriter2752.lean)
- [`src/ReaderStepsOff2752.lean`](../../src/ReaderStepsOff2752.lean)

Together these five modules supply the R9 physical witnesses (`lastWriter`, `so : StepsOff`,
`bytes`, `issueLog` / `signal`) and the population-summed residual bounds (`hI_pop`, `hKb`,
`hL_pop`) consumed by [`src/ReaderSupply2752.lean`](../../src/ReaderSupply2752.lean) and
[`src/ReaderGrid2752.lean`](../../src/ReaderGrid2752.lean).

---

## 1. Quantifier Scope for the Residual Bounds (`installedPath2752_gates_pop`)

In [`ReaderGuards2752.md`](ReaderGuards2752.md) §§2, 4 and
[`src/ReaderGrid2752.lean`](../../src/ReaderGrid2752.lean), each exterior $\omega \in \Omega_0$
fixes the service tape $d_\omega \in \mathrm{Tp}\,N$, deep rule $\Delta_\omega$, raw tree $t_\omega$,
label assignment $x_\omega$, and the $V_p$ quarter-nonce tables across the secret-key pair grid
$(a, s) \in \mathrm{Fin}\,2^{128} \times \mathrm{Fin}\,2^{128}$ (`H = 2^{128}`).

1. **Pointwise per-$\omega$ marker bound (`hKb`):**
   On a usable exterior (`Us ω`), each pair $(a, s)$ has its own reached signing steps and disjoint
   $3{,}115{,}008$-query padding intervals, so
   $$119808 \sum_{a,s} K_c(\omega,a,s) \le \sum_{a,s} \mathrm{star}(\omega,a,s) + 119808 \sum_{a,s} M(\omega,a,s) + 3115008 \cdot 2^{40} \cdot H^2 \cdot \mathbf{1}_{\neg \mathrm{Us}(\omega)}$$
   holds pointwise for every $\omega \in \Omega_0$ (`hKb_of_markers`), and sums over $\Omega_0$ via
   $|\{\omega : \neg \mathrm{Us}(\omega)\}| = \varepsilon |\Omega_0|$.
2. **Population-summed launch and linked-order bounds (`hI_pop`, `hL_pop`):**
   Once $\omega$ fixes the tape $d_\omega$ and the omitted block $V_p$, no averaging over tape draws
   or $V_p$ fibers remains within a single $\omega$. Integrating over the full population
   $Z = \Omega_0 \times \mathrm{Fin}\,H \times \mathrm{Fin}\,H$ (with $I = L = \mathrm{False}$ off
   $\mathrm{Us}(\omega)$ and $K_c$ defined on all of $Z$, as in
   [`src/Uniform2752PlayerResidual.lean`](../../src/Uniform2752PlayerResidual.lean) `residual_sum`
   and [`ReaderGuards2752.md`](ReaderGuards2752.md) §4) yields:
   $$\sum_{\omega,a,s} \mathbf{1}_{I(\omega,a,s)} \le \frac{|\Omega_0| H^2}{2^{1500}} + 119808 f \sum_{\omega,a,s} K_c(\omega,a,s),$$
   $$\sum_{\omega,a,s} \mathbf{1}_{L(\omega,a,s)} \le |\Omega_0| H^2 \cdot 6 N f^2, \qquad f = 2^{-128}.$$
   `residual_pop` and `installedPath2752_gates_pop` in
   [`src/ReaderResidual2752.lean`](../../src/ReaderResidual2752.lean) consume `(hI_pop, hKb, hL_pop)`
   and deliver the identical `GridBounds.path` conclusion as `installedPath2752_gates`.

---

## 2. Module-by-Module Summary of Delivered Theorems

### 2.1 `src/ReaderResidual2752.lean` — Marker, Linked-Order, and $V_p$ Fiber Bounds

Namespace: `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`

- **Middle hit bridge (`hM`):**
  - `hitMid_iff_mid`, `ind_hitMid_le_middleCount`: identifies `ReaderGrid2752.HitMid` with
    `Uniform2752PlayerResidual.Mid` on usable exteriors and proves
    $\mathbf{1}_{\exists i < N,\, \mathrm{HitMid}\,i} \le \mathrm{middleCount}$ (`M`).
- **Pointwise marker accounting (`hKb`):**
  - `kc_unusable_le`: proves $119808 \cdot \mathrm{kcOf}\,P_p \le 3115008 \cdot 2^{40}$ off `Us ω`
    from any injection of active places into $\mathrm{Fin}\,2^{40} \times \mathrm{Fin}\,26$
    ($26 \cdot 119808 = 3115008$).
  - `kc_usable_le`: proves $119808 \cdot \mathrm{kcOf}\,P_p \le \mathrm{starCount} + 119808 \cdot \mathrm{middleCount}$
    on `Us ω` by combining disjoint $3{,}115{,}008$-`Star` padding windows ($\le 26$ places per
    reached sign) with injective `Mid` hit steps for unreached places.
  - `hKb_of_markers`: sums across $(a, s) \in \mathrm{Fin}\,H \times \mathrm{Fin}\,H$ to prove the
    exact per-$\omega$ `hKb` premise.
- **Linked-order tape filtration (`hL_pop`):**
  - `card_target2_le`: proves $|\{w \in \{0,1\}^{256} : w \bmod 2^{119} = a \wedge ((w / 2^{128}) \bmod 2^{64}) \bmod 131 = b\}| \le h_2 \cdot 2^{256}$
    with $h_2 = 4 \cdot \mathrm{readerM} = 4 \lceil 2^{64}/131 \rceil / 2^{192}$.
  - `card_target3_le`: proves $|\{w \in \{0,1\}^{256} : w \bmod \lfloor 2^{128}/5 \rfloor = r_0\}| \le 5 \cdot 2^{128} + 6 = h_3 \cdot 2^{256}$
    with $h_3 = 5 f + 6 f^2$.
  - `linked_scalar_bound`: proves $N f^2 + \binom{N}{2} f^2 (h_2 + 3 h_3) \le 6 N f^2$ for all
    $N \le 2^{127}$.
  - `sum_ind_splitAt`, `tape_linked_sum`, `hL_of_tapes`: integrates adaptive single-step and
    ordered-pair targets over `d : Tp N` via `Equiv.piSplitAt` and lifts across any decomposition
    $E_0 \times \mathrm{Tp}\,N \simeq \Omega_0$.
- **$V_p$-deletion fiber integration (`hI_pop`) and grid assembly:**
  - `hI_of_vp_fibers`: integrates conditional quarter-nonce repeat events ($\le 119808 f$ per place
    $p \in P$ on good bases) outside a bad set of density $\le 2^{-1500}$ over $Z$.
  - `residual_pop`, `installedPath2752_gates_pop`: population-summed drop-in grid path theorems.

### 2.2 `src/ReaderBytes2752.lean` — Wire Quotient Inversions and `bytes` Contradiction

Namespace: `Alias29.U2752.Verifier.Bind`

- **Inverse quotient identities ([`Uniform2754WorkerThreeBytes.md`](Uniform2754WorkerThreeBytes.md) §4 eqs. (3)–(5)):**
  - `pathQuotient_recover`, `pathQuotient_of_foldValid`, `pathQuotient_of_handoff`: proves
    `pathQuotient m (recover m q cur) = q` for every modulus $m > 0$ (both power-of-two and
    radix-$131$ split moduli) under `Sibling.Good m q cur`.
  - `leafQuotient_recover`: proves `LayerFields.combined w l v / newCT l.val = (w.leaf l).val`
    whenever `v.carry < newCT l.val` ($l \in \mathrm{Fin}\,4$).
  - `topQuotient_recover`: proves that for `z' = Last.candidate q t' x pk / 2^19 / 5`,
    `z' / 75723 = q.val` and `z' % 75723 = t'.val`.
- **Top-token decoder link and full 180-field wire binding (§5):**
  - `pick_of_top_operand`: matching `(Last.candidate q (Digest.layout a).2 x pk / 2^19 / 5) % 75723`
    forces `Digest.pick mark a.val = some (Digest.layout a).1.1`.
  - `sig_eq_of_fields`, `sig_ext`, `BoundTo`, `bind_decoded`, `bind_accepted`: any accepted
    `images2752` signature `(m, pk, bytes)` bound across its salt, guard, 132 marks, 5 nonces, and
    41 sibling quotients to an issued record `s₀` satisfies `bytes = Wire.pack s₀`.
  - `bytes_not_signed`: on any fresh accepted forgery `(v, log)` (`¬ log.Contains v.message v.signature`),
    a bound log entry `log.Contains v.message b₀` yields `False`.

### 2.3 `src/ReaderIssueLog2752.lean` — Padded Walk Replay and `issueLog` / `signal`

Namespace: `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`

- **Eager-core replay alignment:**
  - `stepEvent`, `replayCore`, `replayCore_later`, `replayCore_signed_empty`,
    `replayCore_seen_of_read`: replays newest-first `History sz` lists into `Core Salt Message Answer`,
    preserving `Later` (`TInv`, `Grow`, `Mono`), ignoring unframed (`frame q = none`) padding reads,
    and proving that any framed read `frame q = some (z, m)` with `T (z, m) = some yA` puts
    `(z, m, yA) ∈ advSeen` or `IsSignedAt _ m z`.
  - `track_eq_replayCore`, `ending_eq_replayCore`: proves that `c.ending d r T x t [] (fun _ => false) n L emptyCore`
    equals `replayCore d r T (((c.service d r T).machine t).run x n).1.2 emptyCore` for every
    `L`-safe tree `t`.
- **Padded-walk completion (`reads`, `pad`, `unpack`, `priced`):**
  - `paddedLen_le_calls`, `walk_unpack_pad_done`, `pad_real_done`, `priced_real_done`: when every
    reached signing call in `compile pg (underCap adv (Q - 2)) tp pk` makes at least $B + 1$ hash
    calls ($3{,}115{,}009$ at $B = 3{,}115{,}008$), both the $N$-step `pad` walk and the $(Q - 2)$-step
    `priced` walk reach `.done true` with the exact padded reverse event history and identical
    `replayCore` state.
- **Verifier message-query extraction and `Stopped.signal`:**
  - `player_eval_win`, `verify2752_reads_msg`: extracts `(v, log)` from a winning `compile` run and
    proves (via `Locate.rejected` on a single-point `BitVec.allOnes 256` perturbation) that an
    accepted `images2752` verification always emits `.read (msg salt v.message) (h (msg salt v.message))`
    at the decoded signature salt.
  - `issueLog_signal_of_history`, `signal_of_kept_pad_2752`, `signal_of_kept_priced_2752`: combines
    walk agreement, `verify2752_reads_msg`, `from_honest`, and `bytes_not_signed` to prove
    `Stopped.signal`.

### 2.4 `src/ReaderLastWriter2752.lean` — First-Present Opening and `lastWriter`

Namespace: `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`

- `diff_sign_iff`, `not_diff_sign_of_eq`: proves `¬ Diff` at `((Raw.sign m k, es), rel)` iff
  `p.sign` on `PublicRun.visible x (fun j => rel j || p.grant es m j)` equals
  `evalWithAnswerFn h (pg .sign (sk, m))`.
- `decoderP_eq_of_usable`: unifies the `strong` and rare branches of `decoderP P v f A` across all
  usable failure masks `f` ([`Uniform2754WorkerThreeIssueLog.md`](Uniform2754WorkerThreeIssueLog.md)
  §5.1 eq. (6)).
- `salt_step_ne`, `ewalk_first_present`, `chosen_eq_of_first_present`,
  `opening_eq_of_first_present`, `opening_eq_of_salt_line`: proves eq. (8) of `IssueLog` §5.2
  (`chosen = some x_idx` and `opening = some (x_idx, y)`) for every walk bound `d.T > idx`
  (covering both $2^{25}$ and $2^{26}$).
- `emitted_pack_eq`, `lastWriter_channel`, `lastWriter_grid`: proves 2,752-byte packed equality from
  180-field agreement (`Records.Emitted`) and discharges `lastWriter` in the exact grid binder shape
  of `installedPath2752_gates` / `installedPath2752_gates_pop`.

### 2.5 `src/ReaderStepsOff2752.lean` — Backwards Local Steps and `so : StepsOff`

Namespace: `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`

- `cached_some_mem`, `first_read_of_history`: proves that every `.read q v` in an agreed $n$-step
  service history has `v = h q` and originates at an earliest uncached public ask step `i₀ < n`
  with `es₀ <:+ (Run p t x n).1.2`.
- `replayCore_grow_of_suffix`, `mem_terminal_of_suffix`: proves `Grow` on `replayCore` along history
  suffixes (`C_{i₀} ⊆ C*`) and lifts helper-closure membership `Event.Mem` to the terminal history.
- `rule_at_gate`, `localStep_deep`, `localStep_deep_unary`, `localStep_deep_pair`,
  `localStep_quarter`, `localStep_middle`, `localStep_upper_chain`, `localStep_upper_fixed`:
  proves all four backwards local-step cases of [`PlayerDescent2752.md`](PlayerDescent2752.md) on
  `ReaderGateOff` off `InputEvent` and `η`.
- `GateDescentTrace`, `stepsAt_of_gate_trace`, `stepsOff_gate`, `stepsOff_grid`: constructs
  `Scan2754P.StepsAt P xsA yA` and discharges `so : StepsOff` in the exact grid binder shape of
  `installedPath2752_gates` / `installedPath2752_gates_pop`.
