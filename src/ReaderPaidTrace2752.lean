import SignLogLowerReturnLoop2752
import SignLogLowerReturnPermit2752
import SignLogPathCut2752
import SignLogUpperQueries2752

/-! Sidecar `PaidRow` trace strengthening (`1.1.1.{5,6,7}.8.4.1`, zero edits to
`SignLogPacketClass2752`) and positive-offset `pc ≠ resultPC l` along
`PathWindow.cut` (`1.1.1.{5,6,7}.8.4.2`).
See Carbon3ReaderRisks23.md §3.2 Steps 3.2–3.3. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer lower callPC resultPC pathPC out)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (Preserved parent)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (parentDigit)
open Alias29.U2752.LowerFrames (count choose)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (query words)
open Alias29.U2752.SignerLog (image)
open Alias29.U2752.SignerLog.Scan.TargetStages (addr stop successPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets
  (w0 w1 tree_row offer_words offer_addr offer_class ht_offer orElse_none orElse_some)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TreePath)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Entry)
open Alias29.U2752.MaskClasses (row2752 kindRow)
open Uniform2752.Reuse.Mask (treeAddr)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (classify_of)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit_bound upperDigits)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

/-! ### 1. Sidecar `PaidRow` trace strengthening (`1.1.1.{5,6,7}.8.4.1`) -/

def PaidRow (p : Place) (l : Layer) (q : Query) : Prop :=
  q.1 = 0 ∧ row2752 q = some (addr (judgeIndex l) p)

def heapPaid (p : Place) (l : Layer) (zs : List Query) : Prop :=
  ∀ q ∈ zs, PaidRow p l q

theorem paidJoin {p : Place} {l : Layer} {qs rs : List Query}
    (a : heapPaid p l qs) (b : heapPaid p l rs) :
    heapPaid p l (qs ++ rs) := fun q mem =>
  (List.mem_append.mp mem).elim (a q) (b q)

private theorem dropHighPaid (x y : Word) (n : ℕ) (big : 16 ≤ n) :
    (x ||| (y <<< n)).toNat % 65536 = x.toNat % 65536 := by
  have eq : (x ||| (y <<< n)).setWidth 16 = x.setWidth 16 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth, BitVec.getElem_shiftLeft, small,
      show ¬ n ≤ i by omega, show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at out
  exact out

private theorem treePacketPaid (p : Place) (l : Layer) (w : ℕ → Word)
    (tree : (w 1).toNat = treeNumber p l) (k : ℕ)
    (kind : k = 1 ∨ k = 9 ∨ k = 2)
    (low : (w 0).toNat % 65536 = 4096 * choose l 0 1 2 + 256 * k) :
    PaidRow p l (Attached.Route.LowerCall.TopHash.packet w) := by
  let q := Attached.Route.LowerCall.TopHash.packet w
  have zero : w0 q = (w 0).toNat := by
    unfold w0 q Attached.Route.LowerCall.TopHash.packet
    rw [query_word 1 le_rfl w (by decide)]
  have one : w1 q = treeNumber p l := by
    unfold w1 q Attached.Route.LowerCall.TopHash.packet
    rw [query_word 1 le_rfl w (by decide)]
    exact tree
  have d : choose l 0 1 2 ≤ (2 : ℕ) := by cases l <;> decide
  have tag : w0 q % 256 = 0 := by omega
  have typ : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨
      w0 q / 256 % 16 = 2 := by omega
  have lay : w0 q / 4096 % 16 = choose l 0 1 2 := by omega
  refine ⟨rfl, ?_⟩
  cases l with
  | ht2 =>
    rw [tree_row rfl tag typ (by omega), lay, one]
    rw [treeAddr, if_pos rfl, dif_pos p.2.2.2.isLt]
    rfl
  | ht1 =>
    have hc := p.2.2.1.isLt
    have hd := p.2.2.2.isLt
    rw [tree_row rfl tag typ (by omega), lay, one]
    rw [treeAddr, if_neg (by decide), if_pos rfl, dif_pos (by omega)]
    simp only [judgeIndex, addr, Option.some.injEq,
      Alias29.U2752.MaskClasses.Addr.suffix.injEq, Prod.ext_iff, Fin.ext_iff]
    omega
  | ht0 =>
    have hb := p.2.1.isLt
    have hc := p.2.2.1.isLt
    have hd := p.2.2.2.isLt
    rw [tree_row rfl tag typ (by omega), lay, one]
    rw [treeAddr, if_neg (by decide), if_neg (by decide), if_pos rfl, dif_pos (by omega)]
    simp only [judgeIndex, addr, Option.some.injEq,
      Alias29.U2752.MaskClasses.Addr.branch.injEq, Prod.ext_iff, Fin.ext_iff]
    omega

private theorem tipLowPaid {l : Layer} {H : Heap} (I : Inputs)
    (leaf : count l / 2 ≤ H.active) :
    (tipHeaderH l I H).toNat % 65536 = 4096 * choose l 0 1 2 + 256 * 1 := by
  rw [tipHeaderH, dropHighPaid _ _ 42 (by decide), dropHighPaid _ _ 41 (by decide),
    dropHighPaid _ _ 40 (by decide), dropHighPaid _ _ 33 (by decide),
    Alias29.U2752.LowerFrames.header, if_neg (Nat.not_lt.mpr leaf),
    BitVec.or_comm, dropHighPaid _ _ 16 (by decide)]
  cases l <;> rfl

private theorem extraLowPaid (x : Word) (d : ℕ) (small : d ≤ 2)
    (low : x.toNat % 65536 = 4096 * d + 256 * 1) :
    (Attached.Route.LowerCall.Tip.tag x).toNat % 65536 = 4096 * d + 256 * 9 := by
  rw [Attached.Route.LowerCall.Tip.tag, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2048 : Word).toNat = 2048 by rfl]
  omega

theorem phasePaid (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState)
    (tree : I.tree.toNat = treeNumber p l)
    (real : PhaseReal l I (RootHit l I) c s) :
    heapPaid p l (queries l I h c) := by
  obtain ⟨H, phase, L⟩ := c
  cases phase with
  | tip =>
    obtain ⟨here, pc, seek⟩ := real
    have leaf := (TipAt.of_case here pc seek).tip
    have low := tipLowPaid I leaf
    have again (r : BitVec 256) :=
      treePacketPaid p l (Attached.Route.LowerCall.Tip.words (tipHeaderH l I H) I.tree r) tree 9
        (.inr (.inl rfl)) (extraLowPaid _ _ (by cases l <;> decide) low)
    intro q mem
    rw [queries, tipCallsH, List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact treePacketPaid p l (tipWordsH l I H) tree 1 (.inl rfl) low
    · cases l with
      | ht0 => cases rest
      | ht1 | ht2 =>
        rw [extraH, List.mem_singleton] at rest
        · subst q
          exact again _
        · intro e; cases e
  | matched li ri =>
    change MatchAt l I H s li ri at real
    intro q mem
    rw [queries, List.mem_singleton] at mem
    subst q
    apply treePacketPaid p l (pairWord l I H li ri) tree 2 (.inr (.inr rfl))
    rw [pairWord, Alias29.U2752.LowerFrames.header, if_pos real.join,
      BitVec.or_comm _ (choose l _ _ _), ← BitVec.or_assoc,
      dropHighPaid _ _ 28 (by decide), dropHighPaid _ _ 16 (by decide)]
    cases l <;> rfl
  | _ => intro q mem; cases mem

theorem trailPaid {l : Layer} {I : Inputs} {h : Hash} {Inv : Heap → Ledger → Prop}
    (B : Books l Inv) (p : Place) (tree : I.tree.toNat = treeNumber p l) :
    ∀ (n : ℕ) (c : Config) (s : MachineState),
      taggedReal l I Inv c s →
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) →
      heapPaid p l (trail l I h c n)
  | 0, _, _, _, _ => fun _ mem => by cases mem
  | n + 1, c, s, real, early => by
    obtain ⟨u, _, nextReal, _, _, _⟩ :=
      taggedStep l I h Inv c s B real.1 (early 0 (Nat.zero_lt_succ n))
    have smaller : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact early (m + 1) (Nat.succ_lt_succ hm)
    rw [trail]
    exact paidJoin (phasePaid p l I h c s tree real.1.1)
      (trailPaid B p tree n (succ l I h c) u nextReal smaller)

open _root_.Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Upper (Loaded load layerNumber first_query)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classifyWords)

def FirstHeader (q : Query) : Prop :=
  w0 q % 256 = 0 ∧ w0 q / 256 % 16 = 1

theorem firstHeader_of_classify {q : Query} {l t j : ℕ}
    (eq : classifyQuery q = .htLeafFirst l t j) : FirstHeader q := by
  unfold classifyQuery at eq
  split at eq
  · cases eq
  · split at eq
    · cases eq
    · change classifyWords (w0 q) (w1 q) = _ at eq
      unfold classifyWords at eq
      repeat' split at eq
      all_goals first | contradiction | (constructor <;> omega)

def FirstPackets (p : Place) (l : Layer) (I : Inputs) (qs : List Query) : Prop :=
  ∀ q ∈ qs, FirstHeader q →
    ∃ (j : Fin 1024) (n : Fin 8), q = (Atom.first j n).query (load I) (layerNumber l) p

theorem firstPackets_append {p : Place} {l : Layer} {I : Inputs} {xs ys : List Query}
    (left : FirstPackets p l I xs) (right : FirstPackets p l I ys) :
    FirstPackets p l I (xs ++ ys) := by
  intro q mem h
  exact (List.mem_append.mp mem).elim (fun x => left q x h) (fun y => right q y h)

private theorem packet_word_zero (w : ℕ → Word) :
    w0 (Attached.Route.LowerCall.TopHash.packet w) = (w 0).toNat := by
  unfold w0 Attached.Route.LowerCall.TopHash.packet
  rw [query_word 1 le_rfl w (by decide)]

private theorem not_first_kind {q : Query} {k n : ℕ}
    (low : w0 q % 65536 = 4096 * n + 256 * k) (small : k < 16) (other : k ≠ 1) :
    ¬ FirstHeader q := by
  rintro ⟨_, first⟩
  have h := Nat.mod_add_div (w0 q) 65536
  omega

theorem phaseFirst {p : Place} {l : Layer} {I : Inputs} (loaded : Loaded l I p)
    (h : Hash) (c : Config) (s : MachineState) (real : PhaseReal l I (RootHit l I) c s) :
    FirstPackets p l I (queries l I h c) := by
  obtain ⟨H, phase, L⟩ := c
  cases phase with
  | tip =>
    obtain ⟨here,pc,seek⟩ := real
    let atTip := TipAt.of_case here pc seek
    intro q mem header
    rw [queries, tipCallsH, List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact ⟨Upper.leaf atTip, Upper.nonce atTip, first_query loaded atTip⟩
    · have low := tipLowPaid I atTip.tip
      cases l with
      | ht0 => cases rest
      | ht1 | ht2 =>
        rw [extraH, List.mem_singleton] at rest
        subst q
        apply False.elim
        apply not_first_kind (n := _) (k := 9) _ (by decide) (by decide) header
        change w0 (Attached.Route.LowerCall.TopHash.packet (Attached.Route.LowerCall.Tip.words _ _ _)) % 65536 = _
        rw [packet_word_zero]
        exact extraLowPaid _ _ (by decide) low
  | matched li ri =>
    change MatchAt l I H s li ri at real
    intro q mem header
    rw [queries, List.mem_singleton] at mem
    subst q
    apply False.elim
    apply not_first_kind (n := choose l 0 1 2) (k := 2) _ (by decide) (by decide) header
    rw [pairQuery, packet_word_zero, pairWord, Alias29.U2752.LowerFrames.header,
      if_pos real.join, BitVec.or_comm _ (choose l _ _ _), ← BitVec.or_assoc,
      dropHighPaid _ _ 28 (by decide), dropHighPaid _ _ 16 (by decide)]
    cases l <;> rfl
  | _ => intro q mem; cases mem

theorem trailFirst {p : Place} {l : Layer} {I : Inputs} {h : Hash} {Inv : Heap → Ledger → Prop}
    (B : Books l Inv) (loaded : Loaded l I p) :
    ∀ (n : ℕ) (c : Config) (s : MachineState),
      taggedReal l I Inv c s →
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) →
      FirstPackets p l I (trail l I h c n)
  | 0, _, _, _, _ => fun _ mem => by cases mem
  | n + 1, c, s, real, early => by
    obtain ⟨u, _, nextReal, _, _, _⟩ :=
      taggedStep l I h Inv c s B real.1 (early 0 (Nat.zero_lt_succ n))
    have smaller : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact early (m + 1) (Nat.succ_lt_succ hm)
    rw [trail]
    exact firstPackets_append (phaseFirst loaded h c s real.1.1)
      (trailFirst B loaded n (succ l I h c) u nextReal smaller)

theorem offer_paid {q : Query} (p : Place) (l : Layer) (one : q.1 = 0)
    (word0 : w0 q = Uniform2752.GiveUp.LogRows.digit p (parentDigit l) * 4096 +
      (4 + 256 * (parentDigit l).val))
    (word1 : w1 q = upperDigits p (parentDigit l)) :
    PaidRow p l q := by
  have hne : w0 q ≠ 3 := by omega
  have e3 := offer_addr p (parentDigit l) one hne (offer_words p (parentDigit l) _ _ word0 word1)
  have hc := offer_class (w0 q) (w1 q) (by omega)
  have hidx : (parentDigit l).val = judgeIndex l := by cases l <;> rfl
  refine ⟨one, ?_⟩
  rw [row2752, classify_of one hne, hc, kindRow, ht_offer, orElse_none, e3, orElse_some, hidx]

def PaidOffersAt (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ t, Preserved s t → PaidRow p l (query (parent l) t)

private theorem entry_callback_word_zero {x : Paid} {d w u s t : MachineState}
    {l : Layer} {y : ℕ} (entry : Entry x d w l y u s) (fr : Preserved s t) :
    w0 (query (parent l) t) = Uniform2752.GiveUp.LogRows.digit x.p (parentDigit l) * 4096 +
      (4 + 256 * (parentDigit l).val) := by
  have lim := digit_bound x.p (parentDigit l)
  have tag : (parent l).tag.toNat = 4 + 256 * (parentDigit l).val := by cases l <;> decide
  have small : 4 + 256 * (parentDigit l).val < 2 ^ 12 := by cases l <;> decide
  rw [w0, query, query_word 1 le_rfl _ (by decide), words, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, entry.callbackDigit fr, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), tag]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small]
  rfl

theorem entry_callbackPaid {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    (entry : Entry x d w l y u s) (fr : Preserved s t) :
    PaidRow x.p l (query (parent l) t) := by
  apply offer_paid x.p l rfl (entry_callback_word_zero entry fr)
  rw [w1, query, query_word 1 le_rfl _ (by decide), words]
  exact entry.callbackUpper fr

theorem entry_callbackNotFirst {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    (entry : Entry x d w l y u s) (fr : Preserved s t) :
    ¬ FirstHeader (query (parent l) t) := by
  rintro ⟨low,_⟩
  rw [entry_callback_word_zero entry fr] at low
  omega

def PaidTogether (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap)
    (s : MachineState) : Prop :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapPaid p l qs ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

def PaidTogetherFirst (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap)
    (s : MachineState) : Prop :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapPaid p l qs ∧
    (Loaded l I p → (∀ u, Preserved s u → ¬ FirstHeader (query (parent l) u)) → FirstPackets p l I qs) ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

theorem togetherPaid_with_first {p : Place} {l : Layer} {I : Inputs} {H : Heap} {s : MachineState}
    (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : PaidOffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H)
    (made : Produced l I H) (archive : Archive l I h H) :
    PaidTogetherFirst p l I h H s := by
  obtain ⟨n, charge, _⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
  let start : Config := ⟨H, .seek, L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  have run (a : MachineState) (seek : AtSeek l I H a) (caller : Caller l I a) :
      ∃ t k, SearchSpan l I h last.H qs L₀ last.L a t k :=
    charge.realize (books_true l) trivial shape seek caller
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have paidQs : heapPaid p l qs :=
    trailPaid (books_true l) p tree n start s ⟨⟨at0, trivial, shape⟩, by intro e; cases e⟩
      charge.early
  have firstQs (loaded : Loaded l I p) : FirstPackets p l I qs :=
    trailFirst (books_true l) loaded n start s ⟨⟨at0, trivial, shape⟩, by intro e; cases e⟩
      charge.early
  obtain ⟨t, k, r⟩ := run s at0 cs
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v, done⟩ := r.fail cost active
    refine ⟨none, qs, v, trivial, done, paidQs, fun loaded _ => firstQs loaded, ?_⟩
    intro b seek cb _
    obtain ⟨y, i, other⟩ := run b seek cb
    exact other.fail cost active
  have hit := r.hit active
  obtain ⟨u, v, j, act⟩ := rootAction h hit r.caller.env r.caller.pos
  let calls := qs ++ [query (parent l) t]
  have ok : heapPaid p l calls := by
    apply paidJoin paidQs
    intro q mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact permit t r.transfer.frame
  have firstCalls (loaded : Loaded l I p)
      (noOffer : ∀ u, Preserved s u → ¬ FirstHeader (query (parent l) u)) :
      FirstPackets p l I calls := by
    apply firstPackets_append (firstQs loaded)
    intro q mem header
    have eq := List.mem_singleton.mp mem
    subst q
    exact (noOffer t r.transfer.frame header).elim
  have lk : Links l last.H := charge.links
  have mine := (pairedTurn p lk hit hit act act (Side.refl l t)).2.1
  have peer (b : MachineState) (seek : AtSeek l I H b) (cb : Caller l I b) (sd : Side l s b) :
      ∃ y i c z m, SearchSpan l I h last.H qs L₀ last.L b y i ∧
        RootHit l I last.H y ∧ SignerLog.Scan.Offers.RootAction h l y c z m ∧
        query (parent l) t = query (parent l) y ∧ Response l I h c z (turn last.H v) ∧
        (turn last.H v = .more → Side l v z) := by
    obtain ⟨y, i, other⟩ := run b seek cb
    have rh := other.hit active
    obtain ⟨c, z, m, action⟩ := rootAction h rh other.caller.env other.caller.pos
    obtain ⟨eq, _, resp, nextSide⟩ := pairedTurn p lk hit rh act action (r.frame.side other.frame sd)
    exact ⟨y, i, c, z, m, other, rh, action, eq, resp, nextSide⟩
  have built : Produced l I last.H := made.last at0 shape charge
  have saved : Archive l I h last.H := archive.search at0 shape charge.early
  cases mode : turn last.H v with
  | done tag =>
    rw [mode] at mine
    have valid : ValidTag l I h tag := by
      unfold turn at mode
      split_ifs at mode <;> cases mode
      · exact trivial
      · exact ⟨built, saved⟩
    refine ⟨tag, calls, v, valid, r.finish cost active act mine, ok, firstCalls, ?_⟩
    intro b seek cb sd
    obtain ⟨y, i, c, z, m, other, rh, action, eq, resp, _⟩ := peer b seek cb sd
    rw [mode] at resp
    unfold calls
    rw [eq]
    exact ⟨z, other.finish cost active action resp⟩
  | more =>
    rw [mode] at mine
    have first := r.repeatAt cost hit act mine
    have nextPermit : PaidOffersAt p l v := fun w fr =>
      permit w (first.frame.trans fr)
    obtain ⟨tag, rs, w, valid, tail, paidTail, firstTail, models⟩ :=
      togetherPaid_with_first h tree first.seek first.caller nextPermit hit.shape active lk built saved
    refine ⟨tag, calls ++ rs, w, valid, first.append tail, paidJoin ok paidTail, ?_, ?_⟩
    · intro loaded noOffer
      exact firstPackets_append (firstCalls loaded noOffer)
        (firstTail loaded fun u fr => noOffer u (first.frame.trans fr))
    · intro b seek cb sd
      obtain ⟨y, i, c, z, m, other, rh, action, eq, resp, nextSide⟩ := peer b seek cb sd
      rw [mode] at resp
      have step := other.repeatAt cost rh action resp
      obtain ⟨w', tail'⟩ := models z step.seek step.caller (nextSide mode)
      unfold calls
      rw [eq]
      exact ⟨w', step.append tail'⟩
termination_by slots s
decreasing_by exact first.smaller

theorem togetherPaid {p : Place} {l : Layer} {I : Inputs} {H : Heap} {s : MachineState}
    (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : PaidOffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H)
    (made : Produced l I H) (archive : Archive l I h H) :
    PaidTogether p l I h H s := by
  obtain ⟨tag,qs,t,valid,run,paid,_,peer⟩ :=
    togetherPaid_with_first h tree at0 cs permit shape one links made archive
  exact ⟨tag,qs,t,valid,run,paid,peer⟩

/-! ### 2. Dry continuation avoids `resultPC l` at positive offsets (`1.1.1.{5,6,7}.8.4.2`) -/

private theorem inside_ne_resultPC {s : MachineState} {l : Layer}
    (here : SignerLog.Scan.PathWindow.Inside s) : s.pc ≠ resultPC l := by
  intro hpc
  rcases here with ⟨hw, _⟩ | hr
  · rw [hpc] at hw; cases l <;> exact absurd hw (by decide)
  · rw [hpc] at hr; cases l <;> exact absurd hr (by decide)

private theorem advancePaid {dest : SignerLog.Scan.Direct.Windows}
    {s t : MachineState} {i : Instruction}
    (valid : SignerLog.Scan.revealWindows.all
      (SignerLog.Scan.Direct.valid (SignerLog.Scan.Direct.checked dest)))
    (here : SignerLog.Scan.Direct.inside SignerLog.Scan.revealWindows s.pc)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch image s = some i ∧ SignerLog.Scan.Direct.inside dest t.pc := by
  obtain ⟨same, check⟩ := SignerLog.Scan.Direct.fetched valid here op
  refine ⟨same, ?_⟩
  unfold SignerLog.Scan.Direct.checked at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at check
    | some m =>
      rw [typ] at check
      rw [classify_sound typ] at step
      exact SignerLog.Scan.Direct.move (m := m) check step

private theorem remainPaid {s t : MachineState} {n c : ℕ}
    (here : SignerLog.Scan.Direct.inside SignerLog.Scan.revealWindows s.pc)
    (past : SignerLog.Scan.Direct.inside SignerLog.Scan.PathWindow.interior s.pc)
    (run : Steps Signer.image s n c t) :
    SignerLog.Scan.Direct.inside SignerLog.Scan.PathWindow.interior t.pc := by
  induction run with
  | refl => exact past
  | step op step _ ih =>
    exact ih (advancePaid SignerLog.Scan.reveal_valid here op step).2
      (advancePaid SignerLog.Scan.PathWindow.interior_valid here op step).2

private theorem before_reveal_avoids {h : Hash} {l : Layer} :
    ∀ {s t : MachineState} {n c : ℕ},
      SignerLog.Scan.PathWindow.Inside s →
      Steps Signer.image s n c t →
      t.pc = successPC l →
      ∀ d, d ≤ n → ∃ b, Prefix image h (stop l) s b d ∧ b.pc ≠ resultPC l
  | s, t, 0, _, here, .refl _, _, d, hd => by
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨s, Prefix.refl, inside_ne_resultPC here⟩
  | s, t, n + 1, _, here, .step _ _ _, _, 0, _ =>
    ⟨s, Prefix.refl, inside_ne_resultPC here⟩
  | s, t, n + 1, _, here, .step op step rest, last, d + 1, hd => by
    rcases here with ⟨first, link⟩ | rev
    · have go : ¬ stop l s := by
        rintro (e | e | e) <;> rw [e] at first <;> cases l <;> exact absurd first (by decide)
      obtain ⟨same, check⟩ := SignerLog.Scan.Direct.fetched
        SignerLog.Scan.PathWindow.validated first op
      have nextInside : SignerLog.Scan.PathWindow.Inside _ := by
        unfold SignerLog.Scan.PathWindow.checked at check
        cases typ : classify _ with
        | none => simp [typ] at check
        | some m =>
          rw [typ] at check
          rw [classify_sound typ] at step
          exact SignerLog.Scan.PathWindow.move (m := m) link check step
      obtain ⟨b, pre, hne⟩ := before_reveal_avoids nextInside rest last d (by omega)
      refine ⟨b, ?_, hne⟩
      rw [Nat.add_comm d 1]
      exact (Prefix.ordinary go same step).trans pre
    · have past := remainPaid (advancePaid SignerLog.Scan.reveal_valid rev op step).2
        (advancePaid SignerLog.Scan.PathWindow.interior_valid rev op step).2 rest
      exact absurd (Or.inl last) (SignerLog.Scan.PathWindow.avoid past l)

private def dispatchWords : Layer → List (BitVec 32)
  | .ht2 => [0x00400313, 0x00651463, 0xedcff06f, 0x00051463]
  | .ht1 => [0x00400313, 0x00651463, 0xd54ff06f, 0x00051463]
  | .ht0 => [0x00400313, 0x00651463, 0xbf0ff06f, 0x00051463]

private theorem dispatchCode (l : Layer) : CodeAt image (resultPC l) (dispatchWords l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem selected_step1 {l : Layer} {s : MachineState} (h : Hash)
    (pc : s.pc = resultPC l) :
    Prefix image h (stop l) s (out s (callPC l + 8)) 1 ∧
      (out s (callPC l + 8)).pc ≠ resultPC l := by
  have code := dispatchCode l
  have first : fetch image s = some (.base (.ADDI .x6 .x0 4)) := by
    cases l <;> exact (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have load : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some (out s (callPC l + 8)) := by
    change some (out s (s.pc + 4)) = _
    rw [pc, resultPC, BitVec.add_assoc]
    rfl
  have go : ¬ stop l s := by unfold stop; rw [pc]; cases l <;> decide
  exact ⟨Prefix.ordinary go first load, by cases l <;> decide⟩

private theorem selected_step2 {l : Layer} {s : MachineState} (h : Hash)
    (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    Prefix image h (stop l) s (out s (callPC l + 16)) 2 ∧
      (out s (callPC l + 16)).pc ≠ resultPC l := by
  let u := out s (callPC l + 8)
  have s1 := (selected_step1 (l := l) h pc).1
  have code := dispatchCode l
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) := by
    cases l <;> exact (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some (out s (callPC l + 16)) := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec]
    have hne : u.getReg .x10 ≠ u.getReg .x6 := by
      change s.getReg .x10 ≠ 4
      rw [hit]
      decide
    simp only [CmpOp.eval, bne_iff_ne, if_pos hne]
    cases l <;> rfl
  have go : ¬ stop l u := by
    unfold stop
    rw [show u.pc = callPC l + 8 from rfl]
    cases l <;> decide
  exact ⟨s1.trans (Prefix.ordinary go test skip), by cases l <;> decide⟩

theorem cut_avoids_result {l : Layer} {r k : ℕ} {pairs : Lower.Pairs} {s : MachineState}
    (h : Hash) (a : Attached.Inputs l r k pairs s)
    (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    ∃ t j, TreePath h l s t j ∧ j ≤ 684 * Lower.depth (lower l) r + 682 ∧
      Lower.Output (lower l) r k pairs s t ∧
      ∀ d, 0 < d → d ≤ j → ∃ b, Prefix image h (stop l) s b d ∧ b.pc ≠ resultPC l := by
  let u := out s (pathPC l)
  have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r pairs u := ⟨a.trail.child, a.trail.other, a.trail.next⟩
  obtain ⟨t, j, c, run, cap, _, res, _⟩ :=
    Lower.to_reveal_framed up a.base a.bound a.row a.cursor a.room a.left a.right trail a.table
  have here : SignerLog.Scan.PathWindow.Inside u :=
    SignerLog.Scan.PathWindow.start (by rw [up]; cases l <;> decide)
  have last : t.pc = successPC l := res.pc
  have pre3 := (SignerLog.Scan.PathWindow.selected_both h pc hit).2
  refine ⟨t, 3 + j, ⟨pre3.trans (SignerLog.Scan.PathWindow.before_reveal here run last), last⟩,
    by omega, ⟨res.pc, res.base, res.strip, res.lo, res.hi, res.target, res.leafNonce,
      res.path, res.frame⟩, ?_⟩
  intro d hpos hle
  match d with
  | 1 => exact ⟨_, selected_step1 h pc⟩
  | 2 => exact ⟨_, selected_step2 h pc hit⟩
  | d' + 3 =>
    obtain ⟨b, pre, hne⟩ := before_reveal_avoids (h := h) here run last d' (by omega)
    refine ⟨b, ?_, hne⟩
    rw [Nat.add_comm d' 3]
    exact pre3.trans pre

#print axioms paidJoin
#print axioms phasePaid
#print axioms trailPaid
#print axioms offer_paid
#print axioms entry_callbackPaid
#print axioms firstHeader_of_classify
#print axioms phaseFirst
#print axioms trailFirst
#print axioms entry_callbackNotFirst
#print axioms togetherPaid_with_first
#print axioms togetherPaid
#print axioms cut_avoids_result
end Alias29.U2752.LogHeap.Logical.Traverse
