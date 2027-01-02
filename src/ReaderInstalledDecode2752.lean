import ReaderInstalledDeep2752
import Uniform2754TransportBottomFields
import Uniform2752CoupledDisj
import Uniform2752ReaderUniformLaw

/-! The full decoder also identifies both deep operands. ReaderInstalledProducer2752 §6. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand UniformOn)
open _root_.Alias29.Contest (extend)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem cell_inj : Function.Injective cellVal := by
  rintro ⟨⟨p,j,i,d⟩,x,y⟩ ⟨⟨p',j',i',d'⟩,x',y'⟩ eq
  simp only [cellVal] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Bottom.packet_indices_eq (Fin.ext eq)
  simp only [Bottom.packet] at eq
  exact Prod.ext rfl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- A decoded deep call with a missing input is disjoint from the seed
forms, independently of the submitted operand's correctness. -/
theorem not_form_of_deep_miss {sz : Sizes} {K : Type} (Δ : Deep sz K)
    {q : Query} {c : DCell} {es : History sz} {location : Loc} {operand : Lab}
    (decoded : deepAt Δ q = some c) (missing : miss Δ es c = some (location, operand)) :
    ¬ Form q := by
  have word := (deepAt_some Δ decoded).2.2
  have byte : q.2.toNat % 256 = 231 := word ▸ deep_low c
  rintro (salt | coef | bottom)
  · have mod_eq : q.2.toNat % 2^64 % 256 = q.2.toNat % 256 :=
      Nat.mod_mod_of_dvd _ (by norm_num)
    rw [salt.2.1, byte] at mod_eq
    omega
  · rw [coef.2.1] at byte
    omega
  · obtain ⟨_, p, i, x, y, word_seed⟩ := bottom
    let seed : DCell := ((p, Bottom.row45, i, ⟨35, by decide⟩), x, y)
    have same : c = seed := cell_inj (word.trans word_seed.symm)
    subst c
    by_cases site : Δ.siteOK Bottom.row45 i
    · have k : kind Δ seed.1 = .seed := by simp [kind, seed, site, Bottom.row45]
      simp [miss, k] at missing
    · have k : kind Δ seed.1 = .out := by simp [kind, seed, site]
      simp [miss, k] at missing

theorem encode_eq (c : DCell) : cellVal c = (deepQuery c).2.toNat := by
  have bound : cellVal c < 2^512 := (Bottom.packet _ _ _ _ _ _).isLt
  change cellVal c = (BitVec.ofNat 512 (cellVal c)).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem deepQuery_inj : Function.Injective deepQuery := by
  intro c c' same
  apply cell_inj
  rw [encode_eq c, encode_eq c', same]

/-- A replacement at a nonseed location's own packet sets its retained label. -/
theorem label_update_at_packet (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) :
    let q := packet (U S h) l
    let moved := Function.update h q word
    packet (U S moved) l = q ∧ U S moved l = deepOperand l word.toFin := by
  intro q moved
  have keep (c : DCell) (other : c.1 ≠ l) : h (deepQuery c) = moved (deepQuery c) := by
    have distinct : deepQuery c ≠ q := by
      intro same
      change deepQuery c = deepQuery (l, operands (U S h) l) at same
      exact other (congrArg Prod.fst (deepQuery_inj same))
    change h (deepQuery c) = Function.update h q word (deepQuery c)
    rw [Function.update_of_ne distinct]
  have address : packet (U S moved) l = q := (packet_eq_of_off_location S h moved l keep).symm
  refine ⟨address, ?_⟩
  rw [unfoldU S moved l, reply, if_neg seed, if_neg out, address]
  change deepOperand l (Function.update h q word q).toFin = deepOperand l word.toFin
  rw [Function.update_self]

/-- Replacing the corresponding finite table entry realizes the same raw reply update. -/
theorem label_update_in_table {D : Finset Query} (S : Loc → BitVec 256) (table : D → BitVec 256)
    (l : Loc) (word : BitVec 256) (seed : form l ≠ .seed) (out : form l ≠ .out)
    (inside : packet (U S (extend D ∅ table)) l ∈ D) :
    let q := packet (U S (extend D ∅ table)) l
    let moved := extend D ∅ (Function.update table ⟨q, inside⟩ word)
    packet (U S moved) l = q ∧ U S moved l = deepOperand l word.toFin := by
  intro q moved
  let h := extend D ∅ table
  have move : moved = Function.update h q word := by
    funext r
    by_cases same : r = q
    · subst r
      change extend D ∅ (Function.update table ⟨q, inside⟩ word) q = Function.update h q word q
      simp [extend, inside]
    · change extend D ∅ (Function.update table ⟨q, inside⟩ word) r = Function.update h q word r
      rw [Function.update_of_ne same]
      by_cases mem : r ∈ D
      · have diff : (⟨r, mem⟩ : D) ≠ ⟨q, inside⟩ := fun eq => same (congrArg Subtype.val eq)
        simp [extend, h, mem, Function.update_of_ne diff]
      · simp [extend, h, mem]
  rw [move]
  exact label_update_at_packet S h l word seed out

/-- Within a class closed under refilling the selected packet, its full word is uniform. -/
theorem word_law_of_packet_refills {D : Finset Query} (S : Loc → BitVec 256)
    (cover : ∀ c : DCell, deepQuery c ∈ D) (l : Loc) (seed : form l ≠ .seed) (out : form l ≠ .out)
    (s : Finset (D → BitVec 256)) :
    let site := fun t : D → BitVec 256 =>
      (⟨packet (U S (extend D ∅ t)) l, cover (l, operands (U S (extend D ∅ t)) l)⟩ : D)
    (∀ t ∈ s, ∀ word, Function.update t (site t) word ∈ s) →
    UniformOn s (fun t => (t (site t)).toFin) := by
  intro site closed
  let obs := fun t : D → BitVec 256 => (t (site t)).toFin
  let refill := fun (_ y : Uniform2754.Menu.Answer) (t : D → BitVec 256) =>
    Function.update t (site t) (BitVec.ofFin y)
  have site_eq (x y : Uniform2754.Menu.Answer) (t : D → BitVec 256) :
      site (refill x y t) = site t := by
    apply Subtype.ext
    exact (label_update_in_table S t l (BitVec.ofFin y) seed out (site t).property).1
  change UniformOn s obs
  apply Uniform2754.Compiler.Tape.ReaderService.Account.UniformOn.of_moves s obs refill
  · intro x y t mem _
    refine ⟨closed t mem _, ?_⟩
    change (refill x y t (site (refill x y t))).toFin = y
    rw [site_eq]
    simp [refill]
  · intro x y t _ eq
    change Function.update (refill x y t) (site (refill x y t)) (BitVec.ofFin x) = t
    rw [site_eq]
    have old : BitVec.ofFin x = t (site t) := by rw [← eq] <;> rfl
    funext q
    by_cases atSite : q = site t
    · rw [atSite, Function.update_self, old]
    · simp [refill, Function.update_of_ne atSite]

theorem decode (Δ : Deep CappedWriter.size Empty) (c : DCell)
    (ok : kind Δ c.1 ≠ .out) : deepAt Δ (deepQuery c) = some c := by
  unfold deepAt
  split
  · next h =>
    exact congrArg some (cell_inj (h.choose_spec.2.2.trans (encode_eq c).symm))
  · next h => exact (h ⟨c,ok,rfl,encode_eq c⟩).elim

def relocateDeepQuery (old new : Loc → Lab) (q : Query) : Query :=
  match deepAt (proto old) q with
  | none => q
  | some c => Equiv.swap (packet old c.1) (packet new c.1) q

theorem relocateDeepQuery_involutive (old new : Loc → Lab) :
    Function.Involutive (relocateDeepQuery old new) := by
  intro q
  cases decoded : deepAt (proto old) q with
  | none => simp [relocateDeepQuery, decoded]
  | some c =>
    have valid : form c.1 ≠ .out := (deepAt_some (proto old) decoded).1
    have atOld : deepAt (proto old) (packet old c.1) = some (c.1, operands old c.1) :=
      decode (proto old) _ valid
    have atNew : deepAt (proto old) (packet new c.1) = some (c.1, operands new c.1) :=
      decode (proto old) _ valid
    by_cases oldPacket : q = packet old c.1
    · have forward : relocateDeepQuery old new q = packet new c.1 := by
        rw [relocateDeepQuery, decoded, oldPacket] <;> simp only [Equiv.swap_apply_left]
      rw [forward, relocateDeepQuery, atNew, Equiv.swap_apply_right]
      exact oldPacket.symm
    · by_cases newPacket : q = packet new c.1
      · have forward : relocateDeepQuery old new q = packet old c.1 := by
          rw [relocateDeepQuery, decoded, newPacket] <;> simp only [Equiv.swap_apply_right]
        rw [forward, relocateDeepQuery, atOld, Equiv.swap_apply_left]
        exact newPacket.symm
      · have fixed : relocateDeepQuery old new q = q := by
          rw [relocateDeepQuery, decoded, Equiv.swap_apply_of_ne_of_ne oldPacket newPacket]
        simp only [fixed]

theorem relocateDeepQuery_comm (old new : Loc → Lab) (q : Query) :
    relocateDeepQuery old new q = relocateDeepQuery new old q := by
  have same : deepAt (proto new) q = deepAt (proto old) q := rfl
  unfold relocateDeepQuery
  rw [same]
  cases deepAt (proto old) q with
  | none => rfl
  | some c =>
    dsimp only
    by_cases atOld : q = packet old c.1
    · rw [atOld, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases atNew : q = packet new c.1
      · rw [atNew, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · simp only [Equiv.swap_apply_of_ne_of_ne atOld atNew, Equiv.swap_apply_of_ne_of_ne atNew atOld]

theorem relocateDeepQuery_at_packet (old new : Loc → Lab) (r : Loc) (valid : form r ≠ .out) :
    relocateDeepQuery old new (packet new r) = packet old r := by
  have decoded : deepAt (proto old) (packet new r) = some (r, operands new r) := decode (proto old) _ valid
  rw [relocateDeepQuery, decoded]
  simp only [Equiv.swap_apply_right]

/-- Move each prescribed word to its packet under the changed label assignment. -/
def refillDeep (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256) : Hash :=
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  fun q => if q = packet want l then word else h (relocateDeepQuery (U S h) want q)

theorem refillDeep_off_deep (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (valid : form l ≠ .out) (q : Query) (off : deepAt (base S h) q = none) :
    refillDeep S h l word q = h q := by
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  have distinct : q ≠ packet want l := by
    intro same
    rw [same, show deepAt (base S h) (packet want l) = some (l, operands want l) from
      decode (base S h) _ valid] at off
    cases off
  unfold refillDeep
  rw [if_neg distinct, relocateDeepQuery, show deepAt (proto (U S h)) q = none from off]

theorem refillDeep_at_packet (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (r : Loc) (valid : form r ≠ .out) :
    let want := Function.update (U S h) l (deepOperand l word.toFin)
    refillDeep S h l word (packet want r) = if r = l then word else h (packet (U S h) r) := by
  intro want
  change (if packet want r = packet want l then word else
    h (relocateDeepQuery (U S h) want (packet want r))) = _
  by_cases same : r = l
  · subst r
    simp
  · have packet_ne : packet want r ≠ packet want l := by
      intro eq
      exact same (congrArg Prod.fst (deepQuery_inj eq))
    rw [if_neg packet_ne, if_neg same, relocateDeepQuery_at_packet _ _ r valid]

/-- A seed refill changes the seed source directly and relocates only the table prescriptions. -/
def refillDeepSeed (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256) : Hash :=
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  fun q => h (relocateDeepQuery (U S h) want q)

theorem labels_refillDeepSeed (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l = .seed) :
    U (Function.update S l word) (refillDeepSeed S h l word) =
      Function.update (U S h) l (deepOperand l word.toFin) := by
  let moved := refillDeepSeed S h l word
  let S' := Function.update S l word
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  change U S' moved = want
  funext r
  refine (measure height).wf.induction r ?_
  intro r prior
  by_cases same : r = l
  · subst r
    change U S' moved l = Function.update (U S h) l (deepOperand l word.toFin) l
    rw [unfoldU S' moved l]
    simp [S', reply, seed]
  have old : want r = U S h r := Function.update_of_ne same
  rw [old, unfoldU S' moved r, unfoldU S h r]
  by_cases isSeed : form r = .seed
  · simp [S', reply, isSeed, Function.update_of_ne same]
  by_cases isOut : form r = .out
  · simp [reply, isSeed, isOut]
  rw [reply_eq S' moved (l := r) prior]
  simp only [reply, if_neg isSeed, if_neg isOut]
  change deepOperand r (h (relocateDeepQuery (U S h) want (packet want r))).toFin =
    deepOperand r (h (packet (U S h) r)).toFin
  rw [relocateDeepQuery_at_packet _ _ r isOut]

theorem refillDeepSeed_restore (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l = .seed) :
    refillDeepSeed (Function.update S l word) (refillDeepSeed S h l word) l (S l) = h := by
  let moved := refillDeepSeed S h l word
  let S' := Function.update S l word
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  have law : U S' moved = want := labels_refillDeepSeed S h l word seed
  have old : U S h l = deepOperand l (S l).toFin := by
    rw [unfoldU S h l, reply, if_pos seed]
  have labels : Function.update (U S' moved) l (deepOperand l (S l).toFin) = U S h := by
    rw [law, ← old]
    funext r
    by_cases same : r = l <;> simp [want, same]
  funext q
  change moved (relocateDeepQuery (U S' moved) (Function.update (U S' moved) l (deepOperand l (S l).toFin)) q) = h q
  rw [labels, law, relocateDeepQuery_comm want (U S h)]
  exact congrArg h (relocateDeepQuery_involutive (U S h) want q)

theorem reply_refillDeepSeed_of_other (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l = .seed) (r : Loc) (other : r ≠ l) :
    let moved := refillDeepSeed S h l word
    let S' := Function.update S l word
    reply S' moved (U S' moved) r = reply S h (U S h) r := by
  intro moved S'
  have law : U S' moved = Function.update (U S h) l (deepOperand l word.toFin) :=
    labels_refillDeepSeed S h l word seed
  rw [law]
  unfold reply
  split_ifs with rseed rout
  · exact Function.update_of_ne other
  · rfl
  · exact congrArg h (relocateDeepQuery_at_packet _ _ r rout)

/-- A joint class closed under seed refill and relocation keeps the selected seed word uniform. -/
theorem word_law_of_seed_relocation (l : Loc) (seed : form l = .seed)
    (s : Finset ((Loc → BitVec 256) × Hash))
    (closed : ∀ t ∈ s, ∀ word,
      (Function.update t.1 l word, refillDeepSeed t.1 t.2 l word) ∈ s) :
    UniformOn s (fun t => (t.1 l).toFin) := by
  let obs := fun t : (Loc → BitVec 256) × Hash => (t.1 l).toFin
  let move := fun (_ y : Uniform2754.Menu.Answer) (t : (Loc → BitVec 256) × Hash) =>
    (Function.update t.1 l (BitVec.ofFin y), refillDeepSeed t.1 t.2 l (BitVec.ofFin y))
  change UniformOn s obs
  apply Uniform2754.Compiler.Tape.ReaderService.Account.UniformOn.of_moves s obs move
  · intro x y t mem _
    exact ⟨closed t mem _, by simp [move, obs]⟩
  · intro x y t _ eq
    have old : BitVec.ofFin x = t.1 l := by rw [← eq] <;> rfl
    apply Prod.ext
    · change Function.update (Function.update t.1 l (BitVec.ofFin y)) l (BitVec.ofFin x) = t.1
      rw [old]
      funext r
      by_cases same : r = l <;> simp [same]
    · change refillDeepSeed (Function.update t.1 l (BitVec.ofFin y))
        (refillDeepSeed t.1 t.2 l (BitVec.ofFin y)) l (BitVec.ofFin x) = t.2
      rw [old, refillDeepSeed_restore t.1 t.2 l (BitVec.ofFin y) seed]

/-- Relocation preserves every other retained deep label. -/
theorem labels_refillDeep (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) :
    U S (refillDeep S h l word) = Function.update (U S h) l (deepOperand l word.toFin) := by
  let moved := refillDeep S h l word
  let want := Function.update (U S h) l (deepOperand l word.toFin)
  change U S moved = want
  funext r
  refine (measure height).wf.induction r ?_
  intro r prior
  by_cases isSeed : form r = .seed
  · have other : r ≠ l := fun same => seed (same ▸ isSeed)
    change U S moved r = Function.update (U S h) l (deepOperand l word.toFin) r
    rw [Function.update_of_ne other, unfoldU S moved r, unfoldU S h r] <;> simp [reply, isSeed]
  by_cases isOut : form r = .out
  · have other : r ≠ l := fun same => out (same ▸ isOut)
    change U S moved r = Function.update (U S h) l (deepOperand l word.toFin) r
    rw [Function.update_of_ne other, unfoldU S moved r, unfoldU S h r] <;> simp [reply, isSeed, isOut]
  have read := refillDeep_at_packet S h l word r isOut
  change moved (packet want r) = if r = l then word else h (packet (U S h) r) at read
  rw [unfoldU S moved r, reply_eq S moved (l := r) prior]
  simp only [reply, if_neg isSeed, if_neg isOut, read]
  change deepOperand r (if r = l then word else h (packet (U S h) r)).toFin =
    Function.update (U S h) l (deepOperand l word.toFin) r
  by_cases same : r = l
  · subst r
    simp
  · rw [if_neg same, Function.update_of_ne same, unfoldU S h r]
    simp only [reply, if_neg isSeed, if_neg isOut]

theorem reply_refillDeep_of_other (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) (r : Loc) (other : r ≠ l) :
    let moved := refillDeep S h l word
    reply S moved (U S moved) r = reply S h (U S h) r := by
  intro moved
  have law : U S moved = Function.update (U S h) l (deepOperand l word.toFin) :=
    labels_refillDeep S h l word seed out
  rw [law]
  unfold reply
  split_ifs with rseed rout
  · rfl
  · rfl
  · have read := refillDeep_at_packet S h l word r rout
    exact read.trans (if_neg other)

theorem packet_refillDeep_same (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) :
    packet (U S (refillDeep S h l word)) l = packet (U S h) l := by
  rw [labels_refillDeep S h l word seed out]
  have prior (r : Loc) (hr : height r < height l) :
      Function.update (U S h) l (deepOperand l word.toFin) r = U S h r := by
    apply Function.update_of_ne
    intro same
    rw [same] at hr
    exact (lt_irrefl _) hr
  unfold packet
  rw [operands_eq prior]

/-- Restoring the old selected word also restores the downstream packet addresses and full table. -/
theorem refillDeep_restore (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) :
    refillDeep S (refillDeep S h l word) l (h (packet (U S h) l)) = h := by
  let moved := refillDeep S h l word
  let q₀ := packet (U S h) l
  have address : packet (U S moved) l = q₀ := packet_refillDeep_same S h l word seed out
  have oldLabel : deepOperand l (h q₀).toFin = U S h l := by
    rw [unfoldU S h l, reply, if_neg seed, if_neg out] <;> rfl
  have restore : Function.update (U S moved) l (deepOperand l (h q₀).toFin) = U S h := by
    rw [oldLabel, show U S moved = Function.update (U S h) l (deepOperand l word.toFin) from
      labels_refillDeep S h l word seed out]
    funext r
    by_cases same : r = l <;> simp [same]
  have fixed : relocateDeepQuery (U S h) (U S moved) q₀ = q₀ := by
    have decoded : deepAt (proto (U S h)) q₀ = some (l, operands (U S h) l) := decode _ _ out
    rw [relocateDeepQuery, decoded, address]
    exact Equiv.swap_apply_left q₀ q₀
  funext q
  change (if q = packet (Function.update (U S moved) l (deepOperand l (h q₀).toFin)) l then h q₀
    else moved (relocateDeepQuery (U S moved) (Function.update (U S moved) l (deepOperand l (h q₀).toFin)) q)) = h q
  rw [restore]
  change (if q = q₀ then h q₀ else moved (relocateDeepQuery (U S moved) (U S h) q)) = h q
  by_cases same : q = q₀
  · simp [same]
  · rw [if_neg same, relocateDeepQuery_comm (U S moved) (U S h)]
    let perm := relocateDeepQuery (U S h) (U S moved)
    have invol := relocateDeepQuery_involutive (U S h) (U S moved)
    have other : perm q ≠ q₀ := fun eq => same (invol.injective (eq.trans fixed.symm))
    change (if perm q = packet (Function.update (U S h) l (deepOperand l word.toFin)) l then word
      else h (relocateDeepQuery (U S h) (Function.update (U S h) l (deepOperand l word.toFin)) (perm q))) = h q
    rw [← labels_refillDeep S h l word seed out, address, if_neg other]
    exact congrArg h (invol q)

def refillDeepTable {D : Finset Query} (S : Loc → BitVec 256) (t : D → BitVec 256)
    (l : Loc) (word : BitVec 256) : D → BitVec 256 :=
  fun q => refillDeep S (extend D ∅ t) l word q.val

theorem extend_refillDeepTable {D : Finset Query} (cover : ∀ c : DCell, deepQuery c ∈ D)
    (S : Loc → BitVec 256) (t : D → BitVec 256) (l : Loc) (word : BitVec 256) (out : form l ≠ .out) :
    extend D ∅ (refillDeepTable S t l word) = refillDeep S (extend D ∅ t) l word := by
  funext q
  by_cases inside : q ∈ D
  · simp [extend, inside, refillDeepTable]
  · have off : deepAt (base S (extend D ∅ t)) q = none := by
      cases decoded : deepAt (base S (extend D ∅ t)) q with
      | none => rfl
      | some c =>
        have shape := deepAt_some (base S (extend D ∅ t)) decoded
        have eq : q = deepQuery c := by
          apply Prod.ext shape.2.1
          exact BitVec.eq_of_toNat_eq (shape.2.2.symm.trans (encode_eq c))
        have mem : q ∈ D := eq.symm ▸ cover c
        exact (inside mem).elim
    rw [refillDeep_off_deep S (extend D ∅ t) l word out q off]
    simp [extend, inside]

/-- A finite class closed under relocation has the exact marginal law of the selected word. -/
theorem word_law_of_deep_relocation {D : Finset Query} (cover : ∀ c : DCell, deepQuery c ∈ D)
    (S : Loc → BitVec 256) (l : Loc) (seed : form l ≠ .seed) (out : form l ≠ .out)
    (s : Finset (D → BitVec 256)) (closed : ∀ t ∈ s, ∀ w, refillDeepTable S t l w ∈ s) :
    UniformOn s (fun t => (extend D ∅ t (packet (U S (extend D ∅ t)) l)).toFin) := by
  let obs := fun t : D → BitVec 256 => (extend D ∅ t (packet (U S (extend D ∅ t)) l)).toFin
  let move := fun (_ y : Uniform2754.Menu.Answer) (t : D → BitVec 256) =>
    refillDeepTable S t l (BitVec.ofFin y)
  change UniformOn s obs
  apply Uniform2754.Compiler.Tape.ReaderService.Account.UniformOn.of_moves s obs move
  · intro x y t mem _
    refine ⟨closed t mem _, ?_⟩
    unfold obs move
    rw [extend_refillDeepTable cover S t l (BitVec.ofFin y) out, packet_refillDeep_same S _ l _ seed out]
    have address := packet_refillDeep_same S (extend D ∅ t) l (BitVec.ofFin y) seed out
    have stable := (congrArg (fun u => packet u l) (labels_refillDeep S (extend D ∅ t) l
      (BitVec.ofFin y) seed out)).symm.trans address
    unfold refillDeep
    rw [stable, if_pos rfl] <;> rfl
  · intro x y t _ eq
    funext q
    change refillDeep S (extend D ∅ (refillDeepTable S t l (BitVec.ofFin y))) l (BitVec.ofFin x) q.val = t q
    have old : BitVec.ofFin x = extend D ∅ t (packet (U S (extend D ∅ t)) l) := by rw [← eq] <;> rfl
    rw [extend_refillDeepTable cover S t l (BitVec.ofFin y) out, old, refillDeep_restore S _ l _ seed out]
    simp [extend, q.property]

def seedCell (sk : SecretKey) (l : Loc) : DCell :=
  (l, ⟨sk.toNat / 2^128, by have := sk.isLt; omega⟩, 0)

theorem seed_indices {l : Loc} (seed : form l = .seed) :
    l.2.1.val = 45 ∧ l.2.2.2.val = 35 := by
  unfold form kind at seed
  split_ifs at seed <;> cases seed
  assumption

theorem seed_gen (sk : SecretKey) (l : Loc) (seed : form l = .seed) :
    Gen sk (deepQuery (seedCell sk l)) := by
  let c := seedCell sk l
  let q := deepQuery c
  have low : q.2.toNat % 256 = 231 := (encode_eq c) ▸ deep_low c
  have ns : ¬ Salt q := by intro s; have := s.2.1; omega
  have nc : ¬ Coef q := by intro s; have := s.2.1; omega
  obtain ⟨row,deg⟩ := seed_indices seed
  refine .inr ⟨ns,.inr ⟨rfl,l.1,l.2.2.1,c.2.1,c.2.2,?_⟩,?_⟩
  · have r : l.2.1 = Bottom.row45 := Subtype.ext row
    have e : l.2.2.2 = (⟨35,by decide⟩ : Bottom.Degree) := Fin.ext deg
    rw [← r,← e]
    exact encode_eq c
  · change candS q = _
    rw [candS,if_neg nc]
    change (deepQuery c).2.toNat / 2^383 = _
    rw [← encode_eq]
    have hr := l.2.1.property
    simp only [c,seedCell,cellVal,Bottom.packet,Bottom.serial,Fin.val_zero]
    omega

#print axioms cell_inj
#print axioms not_form_of_deep_miss
#print axioms encode_eq
#print axioms deepQuery_inj
#print axioms label_update_at_packet
#print axioms label_update_in_table
#print axioms word_law_of_packet_refills
#print axioms decode
#print axioms relocateDeepQuery_involutive
#print axioms relocateDeepQuery_comm
#print axioms relocateDeepQuery_at_packet
#print axioms refillDeep_off_deep
#print axioms refillDeep_at_packet
#print axioms labels_refillDeepSeed
#print axioms refillDeepSeed_restore
#print axioms reply_refillDeepSeed_of_other
#print axioms word_law_of_seed_relocation
#print axioms labels_refillDeep
#print axioms reply_refillDeep_of_other
#print axioms packet_refillDeep_same
#print axioms refillDeep_restore
#print axioms extend_refillDeepTable
#print axioms word_law_of_deep_relocation
#print axioms seed_indices
#print axioms seed_gen
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
