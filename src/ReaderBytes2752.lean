import SignEmittedVerifier2752

/-! R9 wire `Bind`, top-token decoder link, and `bytes` contradiction
(`Uniform2754WorkerThreeBytes.md` §§1, 4–5, `ReaderSignal2752` `bytes : Keep → Signed → False`).

* `pathQuotient_recover` (Bytes §4.1 eq. (3)): on any accepted path reconstruction (`Sibling.Good`),
  `pathQuotient m (recover m q cur) = q`; specialized to `PathFold.valid` and `PathLast.sibling`.
* `leafQuotient_recover` (Bytes §4.2 eq. (4)): for `carry < newCT l.val`,
  `LayerFields.combined w l v / newCT l.val = (w.leaf l).val`.
* `topQuotient_recover` (Bytes §4.3 eq. (5)): `z' = Last.candidate q t' x pk / 2^19 / 5` satisfies
  `z' / 75723 = q.val` and `z' % 75723 = t'.val`.
* `pick_of_top_operand` (Bytes §5 Decoder): if the prescribed mark matches `(y / 2^19 / 5) % 75723`
  for the verifier's reconstructed opposite top operand `y`, then
  `Digest.pick mark a.val = some (Digest.layout a).1.1`.
* `bind_decoded`, `bind_accepted` (Bytes §5 Equality of replies): an accepted `(m, pk, bytes)` on
  `images2752` agrees byte-for-byte (`bytes = Wire.pack s₀`) with any issued signature `s₀` at the
  same salt that encodes the same guard, 132 marks, 5 nonces, and quotient encodings of the 41
  reconstructed siblings.
* `bytes_not_signed`: on a `readerClosed` / `keptWin` forgery `(v, log)` (`¬ log.Contains …` and
  `(machinePrograms images2752 .verify …).isSome = true`), a bound log entry at `(v.message, salt)`
  implies `False`.
-/

set_option autoImplicit false
namespace Alias29.U2752.Verifier.Bind
open ShrincsGolf OracleComp
open Uniform2752.Digest (Accepted Place Mark Token good)
open Uniform2752.CountScreen (newCT)
open Descriptors (profileIndex)
open Reference (Decoded candidate accepted_iff)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

/-! ### Inverse quotient identities (Bytes §4 eqs. (3)–(5)) -/

/-- Bytes §4.1 (3): accepted path sibling reconstruction inverts `pathQuotient`. -/
theorem pathQuotient_recover {m q cur : ℕ} (hm : 0 < m) (hq : q % 131 < 131)
    (good : Sibling.Good m q cur) :
    pathQuotient m (recover m q cur) = q := by
  unfold pathQuotient recover Sibling.Good Sibling.body at *
  by_cases mask : m &&& (m - 1) = 0
  · rw [if_pos mask, if_pos mask, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
  · rw [if_neg mask, if_neg mask]
    have hb : m * (q / 131) + cur % 2^120 % m < 2^120 := good.resolve_left mask
    have hmod : (m * (q / 131) + cur % 2^120 % m + (q % 131) * 2^120) % 2^120 =
        m * (q / 131) + cur % 2^120 % m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    have hdiv120 : (m * (q / 131) + cur % 2^120 % m + (q % 131) * 2^120) / 2^120 = q % 131 := by
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2^120), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hdivm : (m * (q / 131) + cur % 2^120 % m) / m = q / 131 := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
    rw [hmod, hdivm, hdiv120]
    have _ := hq
    exact Nat.div_add_mod q 131

theorem pathQuotient_of_foldValid {k : Fin 4} (sig : Wire.Sig2752 k) (i : Fin 36)
    (x : BitVec 128) (hv : PathFold.valid sig i x) :
    pathQuotient (Wire.pathMod k i) (recover (Wire.pathMod k i) (sig.path i).val x.toNat) =
      (sig.path i).val :=
  pathQuotient_recover (Sibling.sizes k i).1 (Nat.mod_lt _ (by decide)) hv

theorem pathQuotient_of_handoff {k : Fin 4} (sig : Wire.Sig2752 k) (i : Fin 3)
    (x : Alias29.Images.Startup.Node) (hok : PathLast.low sig i x < 2^120) :
    let j := PathBudget.handoff k i.succ
    pathQuotient (Wire.pathMod k j) (PathLast.sibling sig i x) = (sig.path j).val := by
  intro j
  have hne : Wire.pathMod k j &&& (Wire.pathMod k j - 1) ≠ 0 := (PathLast.moduli k i).2
  have hrec : PathLast.sibling sig i x = recover (Wire.pathMod k j) (sig.path j).val x.toNat := by
    unfold PathLast.sibling PathLast.low Sibling.body recover
    rw [if_neg hne]
  rw [hrec]
  exact pathQuotient_recover (Sibling.sizes k j).1 (Nat.mod_lt _ (by decide)) (.inr hok)

/-- Bytes §4.2 (4): leaf sibling reconstruction inverts division by the layer carry `newCT l`. -/
theorem newCT_pos (l : Fin 4) : 0 < newCT l.val := by
  revert l; decide

theorem leafQuotient_recover {k : Fin 4} (w : Wire.Sig2752 k) (l : Fin 4)
    (v : Uniform2752.CountScreen.Draw.Entry l.val) (hc : v.carry < newCT l.val) :
    LayerFields.combined w l v / newCT l.val = (w.leaf l).val := by
  unfold LayerFields.combined
  rw [Nat.mul_comm (w.leaf l).val (newCT l.val), Nat.mul_add_div (newCT_pos l),
    Nat.div_eq_of_lt hc, Nat.add_zero]

/-- Bytes §4.3 (5): opposite top node reconstruction inverts both `field 139` and the token. -/
theorem topQuotient_recover (q : Last.Field139) (t' : Token)
    (x : Alias29.Images.Startup.Node) (pk : PublicKey) :
    let z' := Last.candidate q t' x pk / 2^19 / 5
    z' / 75723 = q.val ∧ z' % 75723 = t'.val := by
  have ht := t'.isLt
  have hd : Last.digit x pk < 5 := by unfold Last.digit; exact Nat.mod_lt _ (by decide)
  have h1 : Last.candidate q t' x pk / 2^19 = Last.upper q t' x pk := by
    unfold Last.candidate
    rw [Nat.mul_comm _ (2^19), Nat.mul_add_div (by decide : 0 < 2^19),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
  have h2 : Last.upper q t' x pk / 5 = q.val * 75723 + t'.val := by
    unfold Last.upper
    rw [Nat.mul_comm _ 5, Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hd, Nat.add_zero]
  dsimp only
  rw [h1, h2, Nat.mul_comm q.val 75723]
  exact ⟨by rw [Nat.mul_add_div (by decide : 0 < 75723), Nat.div_eq_of_lt ht, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]⟩

/-! ### Decoder token identification (Bytes §5 Decoder) -/

theorem pick_of_top_operand (a : Accepted) (q : Last.Field139)
    (x : Alias29.Images.Startup.Node) (pk : PublicKey) (mark : Mark)
    (hmark : (mark (Uniform2752.Digest.layout a).1).val =
      (Last.candidate q (Uniform2752.Digest.layout a).2 x pk / 2^19 / 5) % 75723) :
    Uniform2752.Digest.pick mark a.val = some (Uniform2752.Digest.layout a).1.1 := by
  have htok : (Uniform2752.Digest.layout a).2 = mark (Uniform2752.Digest.layout a).1 := by
    apply Fin.ext
    rw [hmark, (topQuotient_recover q (Uniform2752.Digest.layout a).2 x pk).2]
  unfold Uniform2752.Digest.pick
  rw [dif_pos a.property]
  dsimp only
  rw [if_pos htok]

/-! ### Full 2,752-byte signature binding (Bytes §5 Equality of replies) -/

theorem sig_eq_of_fields {k : Fin 4} {s₁ s₂ : Wire.Sig2752 k}
    (h : Wire.fields s₁ = Wire.fields s₂) : s₁ = s₂ := by
  apply Wire.pack_injective k
  apply BitVec.eq_of_toNat_eq
  rw [(Wire.pack_toNat s₁).1, (Wire.pack_toNat s₂).1, h]

theorem sig_ext {k : Fin 4} {s₁ s₂ : Wire.Sig2752 k}
    (hsalt : s₁.salt.val = s₂.salt.val)
    (hguard : s₁.guard.val = s₂.guard.val)
    (hmarks : ∀ i : Fin 131, (s₁.marks i).val = (s₂.marks i).val)
    (hlast : s₁.lastTip.val = s₂.lastTip.val)
    (hln : ∀ i : Fin 4, (s₁.leafNonce i).val = (s₂.leafNonce i).val)
    (hrn : s₁.ringNonce.val = s₂.ringNonce.val)
    (htop : s₁.top.val = s₂.top.val)
    (hleaf : ∀ i : Fin 4, (s₁.leaf i).val = (s₂.leaf i).val)
    (hpath : ∀ i : Fin 36, (s₁.path i).val = (s₂.path i).val) : s₁ = s₂ := by
  apply sig_eq_of_fields
  unfold Wire.fields
  simp only [hsalt, hguard, hlast, hrn, htop]
  have em : (fun i : Fin 131 => (s₁.marks i).val) = (fun i => (s₂.marks i).val) := funext hmarks
  have eln : (fun i : Fin 4 => (s₁.leafNonce i).val) = (fun i => (s₂.leafNonce i).val) := funext hln
  have elf : (fun i : Fin 4 => (s₁.leaf i).val) = (fun i => (s₂.leaf i).val) := funext hleaf
  have ep : (fun i : Fin 36 => (s₁.path i).val) = (fun i => (s₂.path i).val) := funext hpath
  rw [em, eln, elf, ep]

/-- Reconstructed operands witnessing equality of all 180 fields of `d : Decoded h m` and `s₀`. -/
structure BoundTo {h : Hash} {m : Message} (d : Decoded h m) (pk : PublicKey)
    (s₀ : Wire.Sig2752 (profileIndex d.digest)) : Prop where
  salt_eq : d.fields.salt.val = s₀.salt.val
  guard_eq : d.fields.guard.val = s₀.guard.val
  marks_eq : ∀ i : Fin 131, (d.fields.marks i).val = (s₀.marks i).val
  lastTip_eq : d.fields.lastTip.val = s₀.lastTip.val
  leafNonce_eq : ∀ i : Fin 4, (d.fields.leafNonce i).val = (s₀.leafNonce i).val
  ringNonce_eq : d.fields.ringNonce.val = s₀.ringNonce.val
  top_op : ∃ x_top : Alias29.Images.Startup.Node,
    (s₀.top).val =
      (Last.candidate d.fields.top (Uniform2752.Digest.layout d.digest).2 x_top pk / 2^19 / 5) / 75723
  leaf_op : ∀ l : Fin 4, ∃ v : Uniform2752.CountScreen.Draw.Entry l.val,
    v.carry < newCT l.val ∧ (s₀.leaf l).val = LayerFields.combined d.fields l v / newCT l.val
  path_op : ∀ i : Fin 36, ∃ cur : ℕ,
    Sibling.Good (Wire.pathMod (profileIndex d.digest) i) (d.fields.path i).val cur ∧
    (s₀.path i).val =
      pathQuotient (Wire.pathMod (profileIndex d.digest) i)
        (recover (Wire.pathMod (profileIndex d.digest) i) (d.fields.path i).val cur)

theorem bind_decoded {h : Hash} {m : Message} {pk : PublicKey} {d : Decoded h m}
    {s₀ : Wire.Sig2752 (profileIndex d.digest)} (hb : BoundTo d pk s₀) :
    d.fields = s₀ ∧ d.encode = Wire.pack s₀ := by
  have heq : d.fields = s₀ := by
    refine sig_ext hb.salt_eq hb.guard_eq hb.marks_eq hb.lastTip_eq hb.leafNonce_eq
      hb.ringNonce_eq ?_ ?_ ?_
    · obtain ⟨x_top, hx⟩ := hb.top_op
      rw [hx, (topQuotient_recover d.fields.top (Uniform2752.Digest.layout d.digest).2 x_top pk).1]
    · intro l
      obtain ⟨v, hc, hv⟩ := hb.leaf_op l
      rw [hv, leafQuotient_recover d.fields l v hc]
    · intro i
      obtain ⟨cur, hg, hcur⟩ := hb.path_op i
      rw [hcur, pathQuotient_recover (Sibling.sizes (profileIndex d.digest) i).1
        (Nat.mod_lt _ (by decide)) hg]
  exact ⟨heq, congrArg Wire.pack heq⟩

theorem machinePrograms_verify_iff (h : Hash) (m : Message) (pk : PublicKey) (bytes : Bytes 2752) :
    (evalWithAnswerFn h
      (Alias29.Contest.machinePrograms images2752 .verify (m, pk, bytes))).isSome = true ↔
    (evalWithAnswerFn h (images2752.run .verify (m, pk, bytes))).output = some () := by
  simp only [Alias29.Contest.machinePrograms, evalWithAnswerFn_map]
  cases (evalWithAnswerFn h (images2752.run .verify (m, pk, bytes))).output with
  | none => simp
  | some u => cases u; simp

theorem bind_accepted {h : Hash} {m : Message} {pk : PublicKey} {bytes b₀ : Bytes 2752}
    (ver : (evalWithAnswerFn h
      (Alias29.Contest.machinePrograms images2752 .verify (m, pk, bytes))).isSome = true)
    (hbind : ∀ d : Decoded h m, d.encode = bytes → candidate h d.digest d.fields pk = some pk →
      ∃ s₀ : Wire.Sig2752 (profileIndex d.digest), Wire.pack s₀ = b₀ ∧ BoundTo d pk s₀) :
    bytes = b₀ := by
  have ok := (machinePrograms_verify_iff h m pk bytes).mp ver
  obtain ⟨d, ⟨henc, hcand⟩, _⟩ := accepted_iff.mp ok
  obtain ⟨s₀, hpack, hb⟩ := hbind d henc hcand
  rw [← henc, (bind_decoded hb).2, hpack]

/-- R9 `bytes` contradiction (`Keep → Signed → False` in `signal_of_parts`):
on a `readerClosed` / `keptWin` forgery `(v, log)`, if `log.Contains v.message b₀` binds to the
accepted verification trace of `v.signature`, then `v.signature = b₀`, contradicting freshness. -/
theorem bytes_not_signed {h : Hash} {pk : PublicKey}
    {v : Forgery images2752.sizes} {log : SigningLog images2752.sizes}
    (novel : ¬ log.Contains v.message v.signature)
    (ver : (evalWithAnswerFn h
      (Alias29.Contest.machinePrograms images2752 .verify
        (v.message, pk, v.signature))).isSome = true)
    (signed : ∃ b₀ : Bytes 2752,
      log.Contains v.message b₀ ∧
      ∀ d : Decoded h v.message, d.encode = v.signature →
        candidate h d.digest d.fields pk = some pk →
        ∃ s₀ : Wire.Sig2752 (profileIndex d.digest), Wire.pack s₀ = b₀ ∧ BoundTo d pk s₀) :
    False := by
  obtain ⟨b₀, hmem, hbind⟩ := signed
  have heq : v.signature = b₀ := bind_accepted ver hbind
  subst heq
  exact novel hmem

#print axioms pathQuotient_recover
#print axioms pathQuotient_of_foldValid
#print axioms pathQuotient_of_handoff
#print axioms leafQuotient_recover
#print axioms topQuotient_recover
#print axioms pick_of_top_operand
#print axioms sig_eq_of_fields
#print axioms sig_ext
#print axioms bind_decoded
#print axioms bind_accepted
#print axioms bytes_not_signed
end Alias29.U2752.Verifier.Bind
