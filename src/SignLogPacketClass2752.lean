import SignLogTarget2752
import SignLogRowDraw2752

/-!
Which address row each packet family of the log signer gets
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Packet checks independent of the loops").

Every lemma here is about a single-block query `q` (`q.1 = 0`). It is stated on the first two
words `a = (unpackWord q.2 0).toNat` and `b = (unpackWord q.2 1).toNat`. In every family the low
byte of `a` is 0, 1, 4 or 231, so `a ≠ 3` and the query is not a message frame.

* `prf_permitted`: tag 1 gets no row.
* `chain_permitted`: tag 0 and kind 0 (a WOTS chain step) get no row.
* `top_permitted`, `suffix_permitted`, `branch_permitted`: tag 0, kind 1, 9 or 2 and layer 2, 1
  or 0 get the HT2, HT1 or HT0 tree address from word one.
* `offer_permitted`: an offer packet for digit `i` of `p` gets `addr i p`.
* `ring_permitted`, `root_permitted`, `join_permitted`: tag 231 with position `a / 256`, owner root
  kind 5 with position `b % 2^48`, and owner join kind 6 with position `b` get `leaf p`.

Each result has the form `permitted u q` of `SignLogTarget2752`. The payload words are free
throughout. There are no hypotheses beyond each lemma's word equations.
-/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Packets
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word mkQuery)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Alias29.U2752.MaskClasses (row2752 kindRow htOfKind offerAddr2752 placeOf posAddr
  judgeAddr2752)
open Alias29.U2752.OfferClass (offerOf offerWords)
open Uniform2752.Reuse.Mask (Addr treeAddr)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit upperDigits decode digit_bound upper_bound)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

/-- The first word of `q` as a number. -/
def w0 (q : Query) : ℕ := (unpackWord q.2 0).toNat
/-- The second word of `q` as a number. -/
def w1 (q : Query) : ℕ := (unpackWord q.2 1).toNat

theorem frame_none {q : Query} (h : w0 q ≠ 3) : frame q = none := by
  cases e : frame q with
  | none => rfl
  | some key =>
    obtain ⟨r,m⟩ := key
    have eq := frame_eq.mp e
    subst q
    exact absurd (by
      unfold w0 msg
      rw [query_word 1 (by decide) _ (by decide)]
      rfl) h

private abbrev cw := classifyWords

variable {q : Query}

theorem classify_of (one : q.1 = 0) (h : w0 q ≠ 3) :
    classifyQuery q = classifyWords (w0 q) (w1 q) := by
  unfold classifyQuery
  rw [frame_none h,if_neg (by simp),if_neg (by simp [one])]
  rfl

theorem offer_of (one : q.1 = 0) (h : w0 q ≠ 3) : offerOf q = offerWords (w0 q) (w1 q) := by
  unfold offerOf
  rw [frame_none h,if_neg (by simp),if_neg (by simp [one])]
  rfl

theorem word_ne {q : Query} (h : w0 q ≠ 3) : unpackWord q.2 0 ≠ 3 :=
  fun e => h (by unfold w0; rw [e]; rfl)

theorem permitted_of_none {u : Addr} (h : w0 q ≠ 3) (none : row2752 q = none) :
    permitted u q :=
  ⟨word_ne h,fun b e => by rw [none] at e; cases e⟩

theorem permitted_of_some {u : Addr} (h : w0 q ≠ 3) (some : row2752 q = .some u) :
    permitted u q :=
  ⟨word_ne h,fun b e => by rw [some] at e; exact (Option.some.inj e).symm⟩

/-- A query that is neither a tree packet, nor an offer, nor an owner packet gets no row. -/
theorem row_none (one : q.1 = 0) (h : w0 q ≠ 3)
    (ht : htOfKind (classifyWords (w0 q) (w1 q)) = none)
    (off : offerWords (w0 q) (w1 q) = none)
    (pl : placeOf (classifyWords (w0 q) (w1 q)) q = none) : row2752 q = none := by
  rw [row2752,classify_of one h,kindRow,ht,offerAddr2752,offer_of one h,off,pl]
  rfl

theorem prf_permitted (u : Addr) (one : q.1 = 0) (tag : w0 q % 256 = 1) : permitted u q := by
  have h : w0 q ≠ 3 := by omega
  apply permitted_of_none h
  have c : classifyWords (w0 q) (w1 q) = .prf := by
    unfold classifyWords; dsimp only; rw [if_neg (by omega),if_pos tag]
  exact row_none one h (by rw [c]; rfl) (by simp [offerWords,tag])
    (by rw [c]; rfl)

theorem chain_permitted (u : Addr) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 0) : permitted u q := by
  have h : w0 q ≠ 3 := by omega
  apply permitted_of_none h
  have n1 : w0 q ≠ 0x80003200 := by omega
  have n2 : ¬ w0 q % 2^33 = 0x80003a00 := by omega
  have off : offerWords (w0 q) (w1 q) = none := by simp [offerWords,tag]
  by_cases lay : w0 q / 4096 % 16 < 4
  · have c : cw (w0 q) (w1 q) = .wotsChain (w0 q / 4096 % 16) (w1 q)
        (w0 q / 65536 % 4096) (w0 q / 2^28 % 32) (w0 q / 2^33 % 128) := by
      unfold cw classifyWords
      dsimp only
      split_ifs <;> (first | rfl | (exfalso; omega))
    unfold cw at c
    exact row_none one h (by rw [c]; rfl) off (by rw [c]; rfl)
  · have c : cw (w0 q) (w1 q) = .other := by
      unfold cw classifyWords
      dsimp only
      split_ifs <;> (first | rfl | (exfalso; omega))
    unfold cw at c
    exact row_none one h (by rw [c]; rfl) off (by rw [c]; rfl)

/-- Tree packets: tag 0, kind 1, 9 or 2 at a layer below 3 get `treeAddr` of word one. -/
theorem tree_row (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 < 3) :
    row2752 q = treeAddr (w0 q / 4096 % 16) (w1 q) := by
  have h : w0 q ≠ 3 := by omega
  have n1 : w0 q ≠ 0x80003200 := by omega
  have n2 : ¬ w0 q % 2^33 = 0x80003a00 := by omega
  have l4 : w0 q / 4096 % 16 < 4 := by omega
  have off : offerWords (w0 q) (w1 q) = none := by simp [offerWords,tag]
  have tail : ∀ k : PacketKind, placeOf k q = none →
      ((offerAddr2752 q).orElse fun _ => (placeOf k q).bind posAddr) = none := by
    intro k e
    rw [offerAddr2752,offer_of one h,off,e]
    rfl
  have fin : ∀ k : PacketKind, htOfKind k = treeAddr (w0 q / 4096 % 16) (w1 q) →
      placeOf k q = none → kindRow k q = treeAddr (w0 q / 4096 % 16) (w1 q) := by
    intro k e1 e2
    unfold kindRow
    rw [e1]
    simp only [tail k e2]
    cases treeAddr (w0 q / 4096 % 16) (w1 q) <;> rfl
  rw [row2752,classify_of one h]
  rcases kind with k | k | k
  · have c : cw (w0 q) (w1 q) = .htLeafFirst (w0 q / 4096 % 16) (w1 q)
        (w0 q / 65536 % 4096) := by
      unfold cw classifyWords
      dsimp only
      split_ifs <;> (first | rfl | (exfalso; omega))
    unfold cw at c
    rw [c]; exact fin _ rfl rfl
  · have c : cw (w0 q) (w1 q) = .htLeafAgain (w0 q / 4096 % 16) (w1 q)
        (w0 q / 65536 % 4096) := by
      unfold cw classifyWords
      dsimp only
      split_ifs <;> (first | rfl | (exfalso; omega))
    unfold cw at c
    rw [c]; exact fin _ rfl rfl
  · have c : cw (w0 q) (w1 q) = .htMerkle (w0 q / 4096 % 16) (w1 q)
        (w0 q / 65536 % 4096) (w0 q / 2^28 % 32) (w0 q / 2^33 % 128) := by
      unfold cw classifyWords
      dsimp only
      split_ifs <;> (first | rfl | (exfalso; omega))
    unfold cw at c
    rw [c]; exact fin _ rfl rfl

theorem top_row (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 2) (tree : w1 q = p.2.2.2.val) :
    row2752 q = some (addr 3 p) := by
  rw [tree_row one tag kind (by omega),lay,tree,treeAddr,if_pos rfl,dif_pos p.2.2.2.isLt]
  rfl

theorem top_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 2) (tree : w1 q = p.2.2.2.val) :
    permitted (addr 3 p) q :=
  permitted_of_some (by omega) (top_row p one tag kind lay tree)

theorem suffix_row (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 1) (tree : w1 q = p.2.2.1.val + 512 * p.2.2.2.val) :
    row2752 q = some (addr 2 p) := by
  have c := p.2.2.1.isLt
  have d := p.2.2.2.isLt
  rw [tree_row one tag kind (by omega),lay,tree,treeAddr,if_neg (by decide),if_pos rfl,
    dif_pos (by omega)]
  simp only [addr,Option.some.injEq,Addr.suffix.injEq,Prod.ext_iff,Fin.ext_iff]
  omega

theorem suffix_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 1) (tree : w1 q = p.2.2.1.val + 512 * p.2.2.2.val) :
    permitted (addr 2 p) q :=
  permitted_of_some (by omega) (suffix_row p one tag kind lay tree)

theorem branch_row (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 0)
    (tree : w1 q = p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)) :
    row2752 q = some (addr 1 p) := by
  have b := p.2.1.isLt
  have c := p.2.2.1.isLt
  have d := p.2.2.2.isLt
  rw [tree_row one tag kind (by omega),lay,tree,treeAddr,if_neg (by decide),if_neg (by decide),
    if_pos rfl,dif_pos (by omega)]
  simp only [addr,Option.some.injEq,Addr.branch.injEq,Prod.ext_iff,Fin.ext_iff]
  omega

theorem branch_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨ w0 q / 256 % 16 = 2)
    (lay : w0 q / 4096 % 16 = 0)
    (tree : w1 q = p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)) :
    permitted (addr 1 p) q :=
  permitted_of_some (by omega) (branch_row p one tag kind lay tree)

theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) : (some a).orElse f = some a :=
  rfl

theorem orElse_none {α : Type} (f : Unit → Option α) : (none : Option α).orElse f = f () :=
  rfl

theorem ht_offer (n : ℕ) : htOfKind (.offer n) = none := rfl

theorem addr_eq (n : ℕ) (p : Place) : addr n p = Uniform2752.GiveUp.LogRows.addr n p := by
  rcases n with _|_|_|n <;> rfl

theorem offer_class (a b : ℕ) (tag : a % 256 = 4) :
    classifyWords a b = .offer (a / 4096 % 16 % 4) := by
  unfold classifyWords; dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_pos tag]

theorem offer_words (p : Place) (i : Fin 4) (a b : ℕ)
    (word0 : a = digit p i * 4096 + (4 + 256 * i.val)) (word1 : b = upperDigits p i) :
    offerWords a b = some ⟨i.val,digit p i,upperDigits p i⟩ := by
  have il := i.isLt
  have tag : a % 256 = 4 := by omega
  have lay : a / 256 % 16 = i.val := by omega
  have hi : a / 4096 = digit p i := by omega
  rw [offerWords,if_pos ⟨tag,by omega⟩,lay,hi,word1]

theorem offer_addr (p : Place) (i : Fin 4) (one : q.1 = 0) (h : w0 q ≠ 3)
    (off : offerWords (w0 q) (w1 q) = some ⟨i.val,digit p i,upperDigits p i⟩) :
    offerAddr2752 q = some (addr i.val p) := by
  unfold offerAddr2752
  rw [offer_of one h,off,addr_eq]
  exact Uniform2752.GiveUp.LogRows.decode p i

/-- An offer packet for digit `i` of `p`: word zero `digit * 4096 + 4 + 256 i` and word one the
upper digits. -/
theorem offer_row (p : Place) (i : Fin 4) (one : q.1 = 0)
    (word0 : w0 q = digit p i * 4096 + (4 + 256 * i.val)) (word1 : w1 q = upperDigits p i) :
    row2752 q = some (addr i.val p) := by
  have h : w0 q ≠ 3 := by omega
  have e3 := offer_addr p i one h (offer_words p i _ _ word0 word1)
  have c := offer_class (w0 q) (w1 q) (by omega)
  rw [row2752,classify_of one h,c,kindRow,ht_offer,orElse_none,e3,orElse_some]

theorem offer_permitted (p : Place) (i : Fin 4) (one : q.1 = 0)
    (word0 : w0 q = digit p i * 4096 + (4 + 256 * i.val)) (word1 : w1 q = upperDigits p i) :
    permitted (addr i.val p) q :=
  permitted_of_some (by omega) (offer_row p i one word0 word1)

/-- The owner position of a place. -/
def pos (p : Place) : ℕ :=
  p.1.val + 2^9 * p.2.1.val + 2^19 * p.2.2.1.val + 2^28 * p.2.2.2.val

theorem pos_lt (p : Place) : pos p < 2^48 := by
  have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.1.isLt; have := p.2.2.2.isLt
  unfold pos; omega

theorem pos_addr (p : Place) : posAddr (pos p) = some (.leaf p) := by
  have a := p.1.isLt; have b := p.2.1.isLt; have c := p.2.2.1.isLt; have d := p.2.2.2.isLt
  rw [posAddr,dif_pos (by unfold pos; omega)]
  simp only [Option.some.injEq,Addr.leaf.injEq,Prod.ext_iff,Fin.ext_iff,pos]
  omega

/-- Owner packets whose classified place is `pos p` get `leaf p`, or no row. -/
theorem owner_permitted (p : Place) (one : q.1 = 0) (h : w0 q ≠ 3)
    (ht : htOfKind (classifyWords (w0 q) (w1 q)) = none)
    (off : offerWords (w0 q) (w1 q) = none)
    (pl : ∀ n, placeOf (classifyWords (w0 q) (w1 q)) q = some n → n = pos p) :
    permitted (addr 0 p) q := by
  refine ⟨word_ne h,fun r e => ?_⟩
  rw [row2752,classify_of one h,kindRow,ht,offerAddr2752,offer_of one h,off] at e
  change (placeOf (classifyWords (w0 q) (w1 q)) q).bind posAddr = some r at e
  cases e' : placeOf (classifyWords (w0 q) (w1 q)) q with
  | none => rw [e'] at e; cases e
  | some n =>
    rw [e',pl n e'] at e
    change posAddr (pos p) = some r at e
    rw [pos_addr] at e
    exact (Option.some.inj e).symm

theorem ring_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 231)
    (place : w0 q / 256 = pos p) : permitted (addr 0 p) q := by
  have h : w0 q ≠ 3 := by omega
  have off : offerWords (w0 q) (w1 q) = none := by simp [offerWords,tag]
  have ht : htOfKind (classifyWords (w0 q) (w1 q)) = none := by
    unfold classifyWords; dsimp only
    rw [if_pos tag]
    split_ifs <;> rfl
  apply owner_permitted p one h ht off
  intro n e
  unfold classifyWords at e; dsimp only at e
  rw [if_pos tag] at e
  split_ifs at e
  all_goals first
    | (simp only [placeOf,Option.some.injEq] at e; rw [← e]; exact place)
    | (simp [placeOf] at e)

theorem root_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 5) (place : w1 q % 2^48 = pos p) : permitted (addr 0 p) q := by
  have h : w0 q ≠ 3 := by omega
  have n1 : w0 q ≠ 0x80003200 := by omega
  have n2 : ¬ w0 q % 2^33 = 0x80003a00 := by omega
  have c : cw (w0 q) (w1 q) = .bgsOwnerRoot (w0 q / 65536 % 4096) := by
    unfold cw classifyWords
    dsimp only
    split_ifs <;> (first | rfl | (exfalso; omega))
  unfold cw at c
  apply owner_permitted p one h (by rw [c]; rfl) (by simp [offerWords,tag])
  intro n e
  rw [c] at e
  simp only [placeOf,Option.some.injEq] at e
  rw [← e]; exact place

theorem join_permitted (p : Place) (one : q.1 = 0) (tag : w0 q % 256 = 0)
    (kind : w0 q / 256 % 16 = 6) (place : w1 q = pos p) : permitted (addr 0 p) q := by
  have h : w0 q ≠ 3 := by omega
  have n1 : w0 q ≠ 0x80003200 := by omega
  have n2 : ¬ w0 q % 2^33 = 0x80003a00 := by omega
  have c : cw (w0 q) (w1 q) =
      .bgsMerkle (w0 q / 2^28 % 32) (w0 q / 65536 % 4096) := by
    unfold cw classifyWords
    dsimp only
    split_ifs <;> (first | rfl | (exfalso; omega))
  unfold cw at c
  apply owner_permitted p one h (by rw [c]; rfl) (by simp [offerWords,tag])
  intro n e
  rw [c] at e
  simp only [placeOf,Option.some.injEq] at e
  rw [← e]; exact place


end
end Alias29.U2752.SignerLog.Scan.TargetStages.Packets
