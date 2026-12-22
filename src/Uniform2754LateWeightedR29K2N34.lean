import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,29⟩
def factors := Factors.ofNum 5280 9807 5956

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53401118816ba6000000000000000000000000000000000000d73401118816ba6000000000000000000000000000000000000d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨516,65538,0xd755e51fded49ce00d72e45d4e4a85af00d7c84cd02edef0200d79381bbd2e1ed800d92feecdae44d0600d90b625cb38464100d992f406246e26b00d95ced62021ec5b00db03a177f2a90dc00d99e1e37bccae7200d9f4174a64acc6400d1e8e07513cb7ef⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨372,65538,0xd948894595892f500d94ae6d1a58a87800d94c748663c7a7800d90e33ab79198ae00d91a8975fc10ee900d92190ba260a3fb00d316761ab99289600d5776c0f9c468e900d5f79d83454991000dd503f6bc4125d200d934dcdc4e018a800dd6bb6ffefd97ac00d94bb2cd47fa4a100dd7882dffd61e0700d94d837abad1f6a00dd65a699062bd9700d926067a1c6c86600dd08aa6947d4f5400d72309087fe20ee00d5f5be53ef3b69000cd4216bfea6def300d949a166193571f00d94bfef22936ca300d94d8ca6e773ea200d90f41a613212f800d91b9770961893400d9229eb4c011e4500d31cde462dd730200d57aa0255668e2000d5fad198ff6be4700dbbc8b26113c56f00d935cb8337d411000dbe192b6721189000d94cbb7c888c57300dbf3669b76d360100d94e9b9b3e7e39400dbdbc549d15d14100d9271474b6742b100db600027014816100d724a3135cf338900d53bb8d0cfb837900cd49589ba42dbd7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨323,69720,0xd79b14e0f58cd8200d79f54d8fa08ce40000000000000000000d5e8f580d7324f000d7036cc1af7f12b0000000000000000000cfb694fbdb1a65400d1e424384c1e4e600dd4fceda233056400d925307e65116c100dd327e7dcc409fd00d9070fae4da83c900dd022534347e7c300d7a23f24e3556cb00db7bb42e990325100d70d2277665372100d9902204d85e59300d35dc64edaab37000d1b0bde8042c0a600c945ab497031aa50000000000000000000d79de9dfe00820a00d7a22d1510e13cb0000000000000000000d5ec808f0b2c1e900d7053d1b432e3af0000000000000000000cfb9da1695987c300d1e6c35f481f26d00dbc087ac50b7b5d00d92711ba9fc52cc00db9abc2844ae76e00d908cbb3954c72700db5b13e7b19499700d7a51995e3319a800db007e6a385ba5500d70ef9af055bbe000d90f1f8daed52f800d35f632e4b93f3300d11de39983b8fcf00c9311b709e6f381⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨306,77679,0xd56eb614a9ab089000000000000000000000000000000000000d3709b56bfc8bfe000000000000000000000000000000000000cd7098dae9272f700db9a17dcef9e00d00d758756752ff3c900db4d5b9185d39d200d71156d86a45eb300d9e93f9a4b4ec6e00d572cb2bcb5788100d931c153727a1d500d387c635631d1cd00d703c5d942be26700cf62614929d263100cddc80e3d64053200c534f4bd3cf8f9d000000000000000000000000000000000000d571ec0113fea8d000000000000000000000000000000000000d373206b8d41e3a000000000000000000000000000000000000cd6c7469f65ed7900db13e8659e6808d00d75bb373c8b507d00d9c28f2fb93ba7700d713de0bc3e17bd00d94be1bed5ecf5100d5760772f19b1ab00d7a14da3ed6c90a00d38a6a21cc2e0a800d5648ef25e2b77b00cf6105045a25a8100cd40d7f11d9db8d00c522d3e2f80e8f7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨478,83690,0xd7f422e428d0d5400d530c78fdb062f900d77977a099a09ff00d3bbe1a5c156cd500d5f86fad0b3b87500d30b7938ffc96d100d518a5022bafe8e00cfdcc9ae1886dbb00d18dea86df7fada00cb197c3c2a97da800c93467e7c2407fc00bfc97c7e3bdba0f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨532,88574,0xcf34607fff53ba200cf3dd77f56532df00cf440eda52001ca00cb8583b3721557600cbc8ef6a5a7c41600cbef59c3e9c295242c3582096db9350700c5e0e3ad3b533f000c74794982834c5300d715064f33b1ffe00d1ba10f0d2321d200d586608913ed4b800d12c81f8455226800d3dd8ba2d19fcc600cf484b0857ec2cb00d1d65711808a35b00cd03dd25412e6b800cf1083eaf123f5500c77ce883c34128f00c5677d03ddf2b7500bd05399bd32578800cf36fdc25891b5b00cf4074c1af9129800cf46ac1cab3e18300cb8a7144f29a3a400cbcddcfbdb0124200cbf447556a4777e42c3753b5f3eae07d00c5ea5cfddb1f1c200c74c5140781ab3c00d70aa8f4c80489c00d1bd1fadcf83bca00d57a192892f596b00d12ea6f59cee75800d3d1032bbd9bc6c00cf4ae84ab12a28300d1cee9b2f26b89200cd0653ee0170dcf00cf13361e03f69ae00c781a52c132717800c563eb99b68c76500bd11039de7df8b5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨603,92203,0xcb6747c52981d5d00cb7205b3c7f28300000000000000000000c7cae1be9b0aec100c90b8ac36d3ac250000000000000000000bfff8f772d91a1d00c32b8067a330f2600d36305af85f461800cf16af566a1107f00d1e049b3a3d354400cd6afbfb875bd5600d11942bbb0275b800cb797fca9a4e90e00cf0dcc6c8ce3e6800c924f481438d50900cb4d8d72b83058c00c3bb240c2627f8700c1a243b015cc24d00b92a791e5e8ca380000000000000000000cb6da7e7360cbb400cb78754fd4e939d0000000000000000000c7d61ed9b1a08f500c9115be2f5c39a70000000000000000000c11a6df18deb51600c33794404e2e07f00d356b621d5d5fa400cf1ac6d1f58670800d1d29c6ef44bb3500cd7092233bcc2bd00d1128d766b746ef00cb7ff9f1f04732800cf099c55f694a8000c92ae5b7db95ceb00cb4d483aa5bd61100c3c81c7d99548fe00c1a12844fe85b1c00b937d3665db7f1a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨641,94065,0xc7a32733ab360e1000000000000000000000000000000000000c51e757e6203c7b000000000000000000000000000000000000bd97929f6e1594700cfa5f33e95244f600cb487e13380891e00cf1818e3796d9da00c9a3f07271dab0700cd4273d8f4ed08700c7ad14a8f8eaf1700cb3253b6fa98ff900c5457c6c8c5651600c77b08af2d77ffb00bfa58520aba468100bdd28092b7c362800b51e221ef9698dd000000000000000000000000000000000000c7aeffe8c558bfb000000000000000000000000000000000000c52907bdd1cffe2000000000000000000000000000000000000bdc3908bf89162400cf97e5caf36a22300cb503e327aabeda00cf107c4980d8a1200c9ae698644fc98900cd3b084babfeccf00c7b90d3abe848e100cb2d829052c181400c5507c29a11312100c779a24111bc32800bfbc9ee6aa43c3500bdd2edd6c2c320700b534698929b0797⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨857,95069,0xcf9ae2278a018f800c78a657d882cf6100cf0d9fbd425f63c00c5f3293c6d9b89b00cd31521471cd5ea00c3f6226b85509e500cb195a3fb878f0a00c16945c7c15c77b00c74198c9e96c4b600bb6e7e34fbebbb300bd7886f4dcbc15700b10ee897a773fe3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1208,96082,0xbff19b9652a01da00c101b02b4c1246c00c10785e9f7021b900bd1b4e1e71ba65e00bd4e642ed979d0d00bd6b7fe2b016bee42b526328e0554eb800b74a5a9820448ec00b7bbcdec3b2396000c91db69927cd9d200c3b8f877d17f74b00c77220a639dd51800c311fff29aaa62c00c59a33159ef423700c10b7f979db86c000c36ca1bcf80eae600bd7df877fc70c7100bf80ddc86d426a400b9009e573d4106c00b714ac1b801acb000ad819c4ab30bed000bff19b9652a01da00c101b02b4c1246c00c10785e9f7021b900bd1b4e1e71ba65e00bd4e642ed979d0d00bd6b7fe2b016bee42b526328e0554eb800b74a5a9820448ec00b7bbcdec3b2396000c91db69927cd9d200c3b8f877d17f74b00c77220a639dd51800c311fff29aaa62c00c59a33159ef423700c10b7f979db86c000c36ca1bcf80eae600bd7df877fc70c7100bf80ddc86d426a400b9009e573d4106c00b714ac1b801acb000ad819c4ab30bed0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨513,96904,0xbd0eb1cd8671bc600bd17d65dab2cbc00000000000000000000b9441fad1186ad600b97cea2e6db9c490000000000000000000b18fa2d91d2cc9900b39efc9fc66737800c5359811615ea0700bfdc12e8d46f8fc00c38e0c9c59a34ad00bf25c5c7d0c853800c1b7d74d03344d400bd1e3710ccf002500bf8e536990e4dfd00b9a2d316860846f00bbd1fcaf33e619100b52ea1ecb0a3bcb00b3378390f090aa500a9ae26bb034cb620000000000000000000bd0eb1cd8671bc600bd17d65dab2cbc00000000000000000000b9441fad1186ad600b97cea2e6db9c490000000000000000000b18fa2d91d2cc9900b39efc9fc66737800c5359811615ea0700bfdc12e8d46f8fc00c38e0c9c59a34ad00bf25c5c7d0c853800c1b7d74d03344d400bd1e3710ccf002500bf8e536990e4dfd00b9a2d316860846f00bbd1fcaf33e619100b52ea1ecb0a3bcb00b3378390f090aa500a9ae26bb034cb62⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨554,96896,0xb930286882dbde4000000000000000000000000000000000000b59013f6d02d520000000000000000000000000000000000000af316c88df01f6a00c14d4dd74425df500bd0045d8f39e9c600bfad5a80672c7a200bb3d5c519027a2a00bdddb076570983f00b9380df5858c68e00bbb7163433e57cf00b5c9571bec8806300b907e0a10b5de3200b124ee405e39d2000af574dcda961c2a00a5a87deea0a70bb000000000000000000000000000000000000b930286882dbde4000000000000000000000000000000000000b59013f6d02d520000000000000000000000000000000000000af316c88df01f6a00c14d4dd74425df500bd0045d8f39e9c600bfad5a80672c7a200bb3d5c519027a2a00bdddb076570983f00b9380df5858c68e00bbb7163433e57cf00b5c9571bec8806300b907e0a10b5de3200b124ee405e39d2000af574dcda961c2a00a5a87deea0a70bb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨745,96734,0xbd68ee6a619536400b915b656dcb762800bbd17838ab9799700b7582c9f6f2a39600bb027cf9088de2d00b550811efeb1fd100b7d42a3297e6d9300b1d461840bcd99100b5098173d18caf600abcfd7d7b74fefa00ab41a7894af06ba00a151a484db88230⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨398,117408,0xb33b380459739a200b347f8cdb73665900b3505905a386cb100af1c89d118eb86b00af53910c06b3cc000af72ebc23067ad942a57a4c82fc2600e00a7fec28fb1d9e0f00a95becf5682cef700bd6eedcefdfbf2800b7b0b976e1219c800bb84bbe9ff234dc00b5b6053f3be354500b95c79156777b0b00b3560ddd1b23d9500b5f35ef55ddbb1300af86d138cdd718800b1a365acca7bfb300a9949076745cb3100a794893a20c8b19009da322c33602d39⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,114820,0xaf3e1b5e30102d100af4a42efd672d9c0000000000000000000ab337ebb3a5b4ed00ab6f03bc67a055f0000000000000000000a3123a22cab3e5f00a539db840f30d7400b958488376fd94600b396282d0309f0800b774df3eae0bc3200b1a4c3104ca494500b557b5ec460cfed00af52c18128429e100b302240c8e1af9b00ab96ccdea35f13800adeaf0be065357000a5d26a7c9b703d200a3d1e6c1eb0e0d50099e181fffb424b0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,113294,0xab52584829c267a000000000000000000000000000000000000a76d1203f6b53180000000000000000000000000000000000009fa489485aaeb3f00b553b27b9d54cd800af902a3d10f114300b37576451a5e39400ada5bce44cb0f8400b15fbd7b3a593fb00ab5c2f55e423e3d00af0fd6daef2071d00a7a7721501ffb2600ab0e138795fb2bd00a1b38804c243c5d00a101a40b817451a0095c33e9c8c67876⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,112533,0xb15c744cb99eed500ab987b90fedbe7b00af818110e27e9f000a9b1462657cff1100ad6cc75ea51db0900a7664e85f13e6fd00ab175c014a27dc000a39e96d526feeda00a7075416bdde618009d3ccc1a0b43c83009be846edd8a193b00915814f8f3712b5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,113142,0xa34ba5d9e128e6700a35853b0ef6801800a360a7775021583009f30ab733a7d597009f6b4b9334389f4009f8cb2fff51935442958e53fda43ae3300990f37c87fff76a00997148e4db98df400ad6b98a2a3b0f8b00a7a5aa2807ca10500ab8eb6db4478a0900a5ba0831625067400a97241cef91cd6500a36653d47d55b6200a7106f2977a0ce4009fa1e56d68f65d200a1cc314b1ac81080099ad4d6e42e8f610097b3ac044e03373008dbf2c13983b4e9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,113913,0x9f5700500c3ad10009f6381e9d11ba5c00000000000000000009b4b50ee574d9b5009b8ad9692d9d2d800000000000000000009327c172efddb3400954f8d3b56e192200a975f9559e45e2800a3ad232d21c9ee700a797f51d946b69900a1c00fc7ec4d56500a57b2beab8e012e009f6c3d806f8825100a31da9ed1cccf7b009bb5504b0219e86009f0e4058b99fe840095f153418a267170095031900efe975e008b03fc585744921⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨295,113928,0x9b71580274381d2000000000000000000000000000000000000978b79775115b060000000000000000000000000000000000008fc8acbf8577aa000a5828f666299cf7009fb8afef114be3f00a3a6812665b1bec009dcde3d62a3865a00a18bda0d07b9871009b7bb73b89f830b009f2f9a5d9efd2670097c9f1714a1b1a1009b2abcf7210e2920091d3f633d24ea3600912073f5f2798e80085eb02b88a70d88⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113892,0xa195e889dc99a51009bcb8d72ddd6234009fbbb251cde721a0099e1ba5201ff9c9009d9f1252d8be04b00978a3835a99001c009b3a1ea733bc0840093c3635904eaf0f009724ff9b09fd04f008d59433f4d44280008d07daab2ccdcec008167502f8351f3f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114539,0x9373eced9f15ebe00938147d35093e0600938a316cf3446f7008f5b1fb8ecfbd17008f98b01d3406754008fbb7dca08e14cc0085e88a36e5cc8b50089410fba6a9a6ea0089a4ba213266ff8009da86442036a6a50097df58d2556e85f009bcbce7a5de76380095f092e86cdc6790099a6e0c10718edf009390185f669ab38009734a95a9d246c5008fd15d163a71490009305af4067ebca80089e3f085849415c0087d00094b3173bb007df656c1a984c25⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114884,0x8f848d8378aa08e008f920aa0b58f00d00000000000000000008b7fb7e2b0514d3008bc424ab515427d00000000000000000008362db111510d43008597770cd3d377a0099b08f996055e560093e7f1f52c081990097d43885209bfdc0091f9cf9a1f7cc040095b155e480da2b9008f9b5495109c836009346144d4f989ff008bf11d8239d1462008f37df89fe57c87008722b7e48c093a9008520f890bee1180007b2f7a15ceff839⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114312,0x8b9d8fe75d88ce900000000000000000000000000000000000087beb6bf53ee0510000000000000000000000000000000000007fc3b3ccb8f92980095b55164abaa671008fed995f447474f0093dc13d0a44dd2e008f01c856926f28d0091bd9563ef6714d008ba8bd47a5fccd0008f561e1bc3b612000890181756781110008b527223714728e008306a9e1f376fa5007fa0bb4cae648ab0071220538d27b19e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113905,0x91b7b134c23a99a008bf06dfc1b2fc65008fdfb9e6f276454008b03b815b457d4e008dc02e7b083be980087a88b83d5f97de008b51c86d0cf3a6e0083e0134d3930dad008733010e73b9202007d0eeb16f372f5d0075cf50e6db092620067e58260c18e657⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114821,0x836608cfd0565ba008379a9dab6fa7eb008384c70cbd6c87b007f1854f89235d25007f6a1db49242d7d007f92614092ee1c00073532e5aaee6d9500779a76e9918a474007918c0e40ebcdd5008db61c8785062d70087ecee8f3f34bae008bd7a1ab785e54c0085fa7d828d57dda0089aaacd97652ed600838c59b54c8ddb100872bec9a7a92cb4007fabd11054f0ead0081bbe3ee440515e00794566b1857d5cc006beda9451a2138b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116427,0x7f4db0018a93d34007f5e7b95ca8f4d700000000000000000007b0364dae43aa96007b51c1c0380f62600000000000000000006dfef89baa6b37f0073a7421776d76790089a2e10fa1fd0d00083d47a000d5b9460087bc37b2f8dec9d0081d970bbc224aba00858afa7e27206f1007f699d859c063f6008314a5fbc71a7ee007b820d5b504582e007dc26a6840d758800754fa264180f4e00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117447,0x7b3c3b2b132269f000000000000000000000000000000000000770fbfa1d1397e70000000000000000000000000000000000006b0772e000f7f4c008585423199dc278007fb1b4339e6e49500839965ab5123c0f007db2a70f4540b2c0081696053f7c5db5007b48d6c7f52d2ef007dfab6d47889f280077563720458bf0c0079ade55a7510b1a006ff9fed43c10dc40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118167,0x8163bcf3839f3fc007b8b4d27a47d0f7007f736c1438abdd7007988c36f73cba01007d43af8f834b0e1007722e1a9cfac4c60079b83c192fda7e400730e61cee4c672900755527a35a7786600673af268a4b3e830000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9409267653633821503639595650693400231871152514916736828140127

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
