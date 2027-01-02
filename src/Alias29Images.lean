import ImageStreamFields2752
import ShrincsGolf.Statements
import Alias29Alphabet
/-! Private Alias29 image assembly. The base RV64 routines are adapted from
ShrincsGolfCandidate.Match.Machine.Img, ImgKeygen and ImgSign (2756).
Modified constants, digest and rank selection, retry scan, ring computation,
wire length and canonical top group check. -/
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
def unpack (w n a : Nat) : List (BitVec w) := List.ofFn fun i : Fin n => BitVec.ofNat w (a >>> (w*i.val))
theorem unpack_len (w n a : Nat) : (unpack w n a).length = n := List.length_ofFn

def lutWord (i : Nat) := 128*(i%39)+79872*(i/39)
def lut : List Byte := List.ofFn fun j : Fin 21060 =>
  (BitVec.ofNat 32 (lutWord (j.val/4))).extractLsb' (8*(j.val%4)) 8
def alphabet : List Byte := unpack 8 510 Alias29.Alphabet.top ++ unpack 8 510 Alias29.Alphabet.second ++ unpack 8 2890 Alias29.Alphabet.middle ++ unpack 8 4050 Alias29.Alphabet.last ++ unpack 8 510 Alias29.Alphabet.guard
def ms := unpack 8 4480 (Alias29.Streams.fields.getD 0 0)
def ro := unpack 8 1424 (Alias29.Streams.fields.getD 1 0)
def top := unpack 8 128 (Alias29.Streams.fields.getD 2 0)
def common : List Byte := alphabet ++ List.replicate 1754 0#8
def signData : List Byte := lut ++ List.replicate 3516 0#8 ++ common ++ ms ++ List.replicate 256 0#8 ++ ro
def verifyData : List Byte := common ++ List.replicate 4736 0#8 ++ ro
def keygenData : List Byte := top ++ (ms.drop 1920).take 640
namespace Keygen
abbrev PC_CODE_kg_start : BitVec 64 := 0x1000#64
abbrev PC_CODE_kg_patch_tail : BitVec 64 := 0x1088#64
abbrev PC_CODE_ms_go : BitVec 64 := 0x1098#64
abbrev PC_CODE_ms_search : BitVec 64 := 0x10d8#64
abbrev PC_CODE_ms_base : BitVec 64 := 0x167c#64
abbrev PC_CODE_ms_kids : BitVec 64 := 0x1690#64
abbrev PC_CODE_ms_hjoin : BitVec 64 := 0x16cc#64
abbrev PC_CODE_ms_htip : BitVec 64 := 0x1708#64
abbrev PC_CODE_ms_append : BitVec 64 := 0x1768#64
abbrev PC_CODE_ms_link : BitVec 64 := 0x17a0#64
abbrev PC_CODE_ms_mark : BitVec 64 := 0x1824#64
abbrev PC_CODE_ms_twins : BitVec 64 := 0x1894#64
abbrev PC_CODE_ms_pair : BitVec 64 := 0x19cc#64
abbrev PC_CODE_ms_next_pair : BitVec 64 := 0x19f4#64
abbrev PC_CODE_ms_read : BitVec 64 := 0x1a3c#64
abbrev PC_CODE_kg_prefix : BitVec 64 := 0x1ab4#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x1ae4#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x1b18#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1b68#64
abbrev PC_CODE_kg_rodec : BitVec 64 := 0x1c1c#64
abbrev PC_CODE_mulmod : BitVec 64 := 0x1c70#64
abbrev PC_CODE_coefs : BitVec 64 := 0x1d38#64
abbrev PC_CODE_poly_at : BitVec 64 := 0x1e78#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x1ecc#64
abbrev PC_CODE_ht_leaf : BitVec 64 := 0x1ee8#64
abbrev PC_CODE_ht_tree : BitVec 64 := 0x209c#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x21f8#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x2214#64
abbrev PC_CODE_KG_fold_go : BitVec 64 := 0x2350#64
abbrev PC_CODE_KG_dbl : BitVec 64 := 0x2354#64
abbrev PC_CODE_kg_root : BitVec 64 := 0x23e4#64
def code := unpack 32 1357 (Alias29.Streams.fields.getD 3 0)
def image : Image := ⟨code, keygenData⟩
theorem facts : image.byteSize = 6196 ∧ dataBase image = 16776448 := by
    simp only [Image.byteSize, dataBase, image, code, keygenData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Keygen
namespace Sign
abbrev PC_CODE_sg_start : BitVec 64 := 0x1000#64
abbrev PC_hot_entry : BitVec 64 := 0x11b8#64
abbrev PC_hot_answer : BitVec 64 := 0x11e8#64
abbrev PC_hot_box3 : BitVec 64 := 0x1298#64
abbrev PC_hot_box2 : BitVec 64 := 0x12a8#64
abbrev PC_hot_box1 : BitVec 64 := 0x12b8#64
abbrev PC_hot_box0 : BitVec 64 := 0x12c8#64
abbrev PC_hot_row : BitVec 64 := 0x12d8#64
abbrev PC_hot_high : BitVec 64 := 0x12f0#64
abbrev PC_hot_ok : BitVec 64 := 0x12f4#64
abbrev PC_hot_skip : BitVec 64 := 0x1344#64
abbrev PC_hot_fail : BitVec 64 := 0x1350#64
abbrev PC_hot_live : BitVec 64 := 0x1354#64
abbrev PC_CODE_SG_ms_far : BitVec 64 := 0x1470#64
abbrev PC_CODE_ms_go : BitVec 64 := 0x1480#64
abbrev PC_CODE_ms_search : BitVec 64 := 0x14c0#64
abbrev PC_CODE_ms_base : BitVec 64 := 0x1a64#64
abbrev PC_CODE_ms_kids : BitVec 64 := 0x1a78#64
abbrev PC_CODE_ms_hjoin : BitVec 64 := 0x1ab4#64
abbrev PC_CODE_ms_htip : BitVec 64 := 0x1af0#64
abbrev PC_CODE_ms_append : BitVec 64 := 0x1b50#64
abbrev PC_CODE_ms_link : BitVec 64 := 0x1b88#64
abbrev PC_CODE_ms_mark : BitVec 64 := 0x1c0c#64
abbrev PC_CODE_ms_twins : BitVec 64 := 0x1c7c#64
abbrev PC_CODE_ms_pair : BitVec 64 := 0x1db4#64
abbrev PC_CODE_ms_next_pair : BitVec 64 := 0x1ddc#64
abbrev PC_CODE_ms_read : BitVec 64 := 0x1e24#64
abbrev PC_CODE_hout_node_c1 : BitVec 64 := 0x1e9c#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x1ecc#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x1f00#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1f50#64
abbrev PC_CODE_sg_mt_pad : BitVec 64 := 0x2004#64
abbrev PC_CODE_mulmod : BitVec 64 := 0x2058#64
abbrev PC_CODE_coefs : BitVec 64 := 0x2120#64
abbrev PC_CODE_poly_at : BitVec 64 := 0x2260#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x22b4#64
abbrev PC_CODE_SG_ht_leaf : BitVec 64 := 0x22d0#64
abbrev PC_CODE_ht_tree : BitVec 64 := 0x2484#64
abbrev PC_CODE_sg_ro_pad : BitVec 64 := 0x25e0#64
abbrev PC_CODE_divmod_128_64 : BitVec 64 := 0x2644#64
abbrev PC_CODE_check_hmsg : BitVec 64 := 0x268c#64
abbrev PC_dh_box3 : BitVec 64 := 0x2790#64
abbrev PC_dh_box2 : BitVec 64 := 0x27a4#64
abbrev PC_dh_box1 : BitVec 64 := 0x27b8#64
abbrev PC_dh_box0 : BitVec 64 := 0x27cc#64
abbrev PC_dh_done : BitVec 64 := 0x27e0#64
abbrev PC_dh_bad : BitVec 64 := 0x27fc#64
abbrev PC_CODE_decode_hmsg_fields : BitVec 64 := 0x2804#64
abbrev PC_CODE_build_dp0_only : BitVec 64 := 0x2c70#64
abbrev PC_CODE_unrank_wots : BitVec 64 := 0x2d2c#64
abbrev PC_CODE_unrank_half : BitVec 64 := 0x2e00#64
abbrev PC_CODE_store_le_bytes : BitVec 64 := 0x2e3c#64
abbrev PC_CODE_muladd_limbs32 : BitVec 64 := 0x2e54#64
abbrev PC_CODE_bgs_sign : BitVec 64 := 0x2e90#64
abbrev PC_ring_forward : BitVec 64 := 0x2f18#64
abbrev PC_ring_yok : BitVec 64 := 0x2f34#64
abbrev PC_ring_xok : BitVec 64 := 0x2f3c#64
abbrev PC_ring_row : BitVec 64 := 0x2f8c#64
abbrev PC_ring_short : BitVec 64 := 0x2fa8#64
abbrev PC_ring_site : BitVec 64 := 0x2ffc#64
abbrev PC_ring_binary : BitVec 64 := 0x306c#64
abbrev PC_ring_left : BitVec 64 := 0x3078#64
abbrev PC_ring_right : BitVec 64 := 0x3084#64
abbrev PC_ring_single : BitVec 64 := 0x3130#64
abbrev PC_ring_capture : BitVec 64 := 0x3194#64
abbrev PC_ring_no_sib : BitVec 64 := 0x31a4#64
abbrev PC_ring_no_guard : BitVec 64 := 0x31b8#64
abbrev PC_CODE_sg_pad : BitVec 64 := 0x32c8#64
abbrev PC_CODE_restore : BitVec 64 := 0x33b8#64
abbrev PC_CODE_ht_open3 : BitVec 64 := 0x33f4#64
abbrev PC_CODE_open_pad : BitVec 64 := 0x3418#64
abbrev PC_CODE_ht_sign : BitVec 64 := 0x34a8#64
abbrev PC_CODE_hs_path : BitVec 64 := 0x387c#64
abbrev PC_CODE_hs_pad : BitVec 64 := 0x38d8#64
abbrev PC_CODE_pack_sig : BitVec 64 := 0x38ec#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x3cb4#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x3cd0#64
abbrev PC_CODE_SG_fold_go : BitVec 64 := 0x3e0c#64
abbrev PC_CODE_salt_tail : BitVec 64 := 0x3e10#64
abbrev PC_CODE_u1_offers : BitVec 64 := 0x3e44#64
abbrev PC_CODE_u_stop : BitVec 64 := 0x3ef0#64
abbrev PC_CODE_u_offer : BitVec 64 := 0x3f38#64
abbrev PC_CODE_u_word : BitVec 64 := 0x3fc0#64
abbrev PC_CODE_u_hit : BitVec 64 := 0x402c#64
abbrev PC_CODE_u2_root : BitVec 64 := 0x408c#64
abbrev PC_CODE_hs_again : BitVec 64 := 0x4198#64
abbrev PC_CODE_hs_pre0 : BitVec 64 := 0x41f4#64
abbrev PC_CODE_fold_ok : BitVec 64 := 0x42d0#64
abbrev PC_CODE_SG_dbl : BitVec 64 := 0x433c#64
def code := unpack 32 3322 (Alias29.Streams.fields.getD 4 0)
def image : Image := ⟨code, signData⟩
theorem facts : image.byteSize = 54248 ∧ dataBase image = 16736256 := by
    simp only [Image.byteSize, dataBase, image, code, signData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Sign
namespace Verify
abbrev PC_CODE_vf_start : BitVec 64 := 0x1000#64
abbrev PC_CODE_hout_node_c1 : BitVec 64 := 0x1190#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x11c0#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x11f4#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1244#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x12f8#64
abbrev PC_CODE_divmod_144_nhtx : BitVec 64 := 0x1314#64
abbrev PC_CODE_divmod_128_64 : BitVec 64 := 0x1378#64
abbrev PC_CODE_check_hmsg : BitVec 64 := 0x13c0#64
abbrev PC_dh_box3 : BitVec 64 := 0x14c4#64
abbrev PC_dh_box2 : BitVec 64 := 0x14d8#64
abbrev PC_dh_box1 : BitVec 64 := 0x14ec#64
abbrev PC_dh_box0 : BitVec 64 := 0x1500#64
abbrev PC_dh_done : BitVec 64 := 0x1514#64
abbrev PC_dh_bad : BitVec 64 := 0x1530#64
abbrev PC_CODE_decode_hmsg_fields : BitVec 64 := 0x1538#64
abbrev PC_CODE_build_dp0_only : BitVec 64 := 0x19a4#64
abbrev PC_CODE_unrank_wots : BitVec 64 := 0x1a60#64
abbrev PC_CODE_unrank_half : BitVec 64 := 0x1b34#64
abbrev PC_CODE_load_le_bytes : BitVec 64 := 0x1b70#64
abbrev PC_CODE_load_le_15 : BitVec 64 := 0x1b9c#64
abbrev PC_CODE_divmod_limbs32 : BitVec 64 := 0x1c48#64
abbrev PC_CODE_unpack_sig : BitVec 64 := 0x1c88#64
abbrev PC_CODE_bgs_verify : BitVec 64 := 0x1f30#64
abbrev PC_ring_forward : BitVec 64 := 0x1f90#64
abbrev PC_ring_yok : BitVec 64 := 0x1fac#64
abbrev PC_ring_xok : BitVec 64 := 0x1fb4#64
abbrev PC_ring_verify_row : BitVec 64 := 0x2038#64
abbrev PC_ring_own_single : BitVec 64 := 0x20d4#64
abbrev PC_ring_vregular : BitVec 64 := 0x20e0#64
abbrev PC_ring_sib_single : BitVec 64 := 0x2180#64
abbrev PC_ring_pair : BitVec 64 := 0x21e4#64
abbrev PC_ring_ordered : BitVec 64 := 0x2210#64
abbrev PC_CODE_ht_verify : BitVec 64 := 0x238c#64
abbrev PC_CODE_path_slots : BitVec 64 := 0x275c#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x2844#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x2860#64
abbrev PC_CODE_fold_go : BitVec 64 := 0x299c#64
abbrev PC_CODE_fold_ok_pad : BitVec 64 := 0x29a0#64
abbrev PC_CODE_spare_bit : BitVec 64 := 0x29c0#64
abbrev PC_CODE_fold_ok : BitVec 64 := 0x29d8#64
abbrev PC_CODE_dbl_stub : BitVec 64 := 0x2a44#64
abbrev PC_CODE_vf_root : BitVec 64 := 0x2ae0#64
abbrev PC_CODE_vf_packed : BitVec 64 := 0x2aec#64
abbrev PC_CODE_vf_join : BitVec 64 := 0x2c38#64
abbrev PC_vf_top_ok : BitVec 64 := 0x2cbc#64
def code := unpack 32 1843 (Alias29.Streams.fields.getD 5 0)
def image : Image := ⟨code, verifyData⟩
theorem facts : image.byteSize = 23756 ∧ dataBase image = 16760832 := by
    simp only [Image.byteSize, dataBase, image, code, verifyData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Verify
def images : Program → Image
  | .keygen => Keygen.image
  | .sign => Sign.image
  | .verify => Verify.image

def candidate : Submission := {
  sizes := { signature := 2755 },
  layout := { message := 48, secretKey := 0, publicKey := 32, signature := 80 },
  image := images }

theorem sizes : (candidate.image .keygen).byteSize + (candidate.image .sign).byteSize +
    (candidate.image .verify).byteSize = 84200 := by
  simp only [candidate, images, Keygen.facts.1, Sign.facts.1, Verify.facts.1]
theorem admission : candidate.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p <;> simp only [candidate, images, Image.Valid, LayoutValid, Keygen.facts.1, Sign.facts.1, Verify.facts.1,
    Keygen.facts.2, Sign.facts.2, Verify.facts.2] <;> decide
#print axioms unpack_len
#print axioms Keygen.facts
#print axioms Sign.facts
#print axioms Verify.facts
#print axioms admission
#print axioms sizes
end Alias29.Images
