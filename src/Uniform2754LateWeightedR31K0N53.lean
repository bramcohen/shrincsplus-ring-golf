import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,53,31⟩
def factors := Factors.ofNum 4808 7882 5322

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨228,65538,0xd5cc7d649f9a72300d5cd3bc814068bc0000000000000000000d729a3b32a6805200d72c37bf2f5ebe40000000000000000000d749213f760a48900d75cf114f2d08ba00d90c4625e91587300d504bb064beb4dd00d96614602727d0100d55c265e0039f5b00d9dd5c63e246ae500d5cdbd7df13caee00db3d3192b5ed5cb00d72dda96c4fc92500db9d0d37c207cc100d76911161eea1bd00dbb3d62d526ea7800d19619c4022617e0000000000000000000d7b54f858d78c7700d7b606b49e6d09d0000000000000000000d91a76c305962eb00d91cf1d4d61cd1b0000000000000000000d9375b35bf287c100d94a6b1dd7c5fe700d7199cc51e9f79d00d5ef83b028f40ae00d777d9b3134466700d74abf19eb6068100d7f4d58ab6e5bff00d7b68381e9d430800d94c570844b353f00d91e84d2e3413cd00d9addf30f2e857d00d95615a8f88456f00d9a7b592819d36300d34ce8b6ae68066⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,65538,0xd72a6c9c9eaf375000000000000000000000000000000000000d7090a527e19401000000000000000000000000000000000000d3ef96ca2fa3c4c00db29d2453adc2dc00d711ba12f82041300db434f9ef196e7600d7272eb24e75fc200db5103707a396fe00d72b5e395c6dd2300db44f57340b711a00d70d49dfc1effd000d9f704d9309490a00d521fe3bf02949c00d5d56525fe85cad00cdfca7d62fd35ee000000000000000000000000000000000000d91b5edacf48640000000000000000000000000000000000000d7f6c204145ab91000000000000000000000000000000000000d5d17bca5da7a9b00d93c683528a8dbb00d9041d6cfd862ac00d957f6943abccc700d9187015804aa9200d9671de2a1c26fa00d91c4752ee98d8700d95b2402306b68b00d7feeecf4b05d2500d90c43068dcdcae00d71157ef85db6d800d3dbb61253e208900cfd296e8190f83d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨344,69188,0xd949c7dd649872400d900cf272bcf5a600d9312d6277ee1fc00d7d2804ed510d3000d9067941a98cdb600d77b40b61500af700d790fcedd23ff9400d5fff63a2a0cde800d5cba812baa1a3100d38282ef9c0eea000d1199b7c7e6814700cb69c01065910a9⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,76555,0xd55e25a9cd8623600d564db74e8671a700d56943a77b94d7a00d3581cda99f88f800d37c4f5c515349500d390ef4a2ac3c0f00cd0c5adf498840300cf629fa2541bd7200cfda455bd93e70300db7bde833dabb5c00d7407f7caf06e0c00db3a2f9345aa29d00d7036351d97e97200d9d967aa69e79ac00d56c4449a4bb19300d934f6978410a0600d39e05be4ee8b8b00d7221349415313f00d111bf80aac4e8500cfa3241bf7a02dc00c72c63fd860dd8800d55deceb46ea69400d564a2b661cb60600d5690ae8f4f91d800d357d3db8108cc800d37c065d386386500d390a64b11d3fde00cd0b4f1d6e8301200cf6219c1669937900cfd9bf7aebbbd0a00d99a657395a3cd600d74051c40a9bccc00d954cdb975cd46800d7033da09f6cf5400d90199138d4f2f800d56c0b8b1e1f5f200d751fb13f3d45d900d39dbcbf35f8f5a00d53efee0340f36600d1117c90340398900cdb17949abcfac700c72af5b3bcf8586⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨505,81745,0xd3204b81c3a47b100d3259f993918e0b0000000000000000000d107fbab39e7c5f00d121d99ec5a3ec80000000000000000000c9b640dedea509c00cbd39fae88c0c5500d9741444d83aee400d5324fb9171616100d91f96e9f7dd7ec00d3cde8a95b1f12800d7915fb9a4eb65200d3294f544ba5c0600d5e30e89b27106200d132ed79a8eb20d00d39d561cdff700b00cd4ebc01d37004600cbae0d0ac6ad60100c373c9fb59fddfb0000000000000000000d31fba5c7abd10000d3250dcbf9d07300000000000000000000d1070cf1c9ff5a400d120e7f84213b370000000000000000000c9ac3fd1d91432d00cbce75eb6109f6c00d793cff67b6199100d531eb5e61ee34e00d739835b4c9d44c00d3cd3bcc5276ac300d5b6ef0eab9de1500d328bd149ddb60e00d509777346e1a3400d131f9f7cf0402e00d1c89318e166f2600cd4c1a81df0cb6500c9cedf78198e43d00c34891cddcb30a3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨531,85241,0xcfaf97cfee0f41b000000000000000000000000000000000000cd7c44aea30ef3d000000000000000000000000000000000000c779d15aa43b70800d7372a734acfe1700d1f825fb957617c00d5cc49f8ca6158400d16ab41395b8c1300d53062c4febe1a600cfb64073e3ac09300d3566e6b216156800cd9c44e74cd34ef00d1079f0cd67bce800c95dbfd108dd77300c907c1a40510cd400bf7c86e9ef406fa000000000000000000000000000000000000cfad74697725d65000000000000000000000000000000000000cd78d894d5619ae000000000000000000000000000000000000c768e3ade7d611100d552b018288befa00d1f6bcf1d99906000d3f7730c363663a00d16972b5807f77600d34e116df716baa00cfb41a814b8d1a300d179fea187df32a00cd98ca8ea7bd06f00cf24ecc1177d40300c954b905459a1a600c71bfec0848655900bf4b8db8cb3fc32⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨505,88134,0xd1fceb6941d1ad100cf72d2e8dc3dd8100d16cdab2929947a00cdff9fd989b4ccf00cfccfb8bc2547a000cd21961ba20bd5800cde60716905b25900c9e574078e85a8a00cb4c2665109631b00c5239938a11890600c33fe17ff5fba8800bb2913ca9e22de8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨391,91057,0xc94844fa2c7230000c952844a83fd29a00c9593f3564e59c800c59f8fd7194cae200c5e4353e3c9ed1e00c705a92a068ed1368bdd91ccb752746900c11270dd490f87d00c16cb50f364cbc600d13ba3349bc0c0500cbf205a8128f5fc00cfb0f47ec40820600cb49483b017832600cf01a7de3411f5300c95dd5054df0c3300cbf151c6b4310d600c7121222f682d1e00c9235eac948cbb900c1a3f37793c64d200c10060662c5549f00b7a084d09e4804c00c94aee0dc75521a00c9552d5e1ee01b100c95be848ffc88df00c5a4698bf52087200c5e90ef31872aac00c70816047478bda68bdf4cef2c977b9700c117235ad7d5a1900c171678cc512d6300d10643feb549df700cbf5666813c6e5a00cf69fda7ac9704d00cb4b8dfcb047b4000cdb114b3d91561400c9607e18e8d3b4b00cba649753850ad500c7147efd646cbe500c7fa94532d1151000c1a8a5f5228c66f00bfb90c239eb83cd00b7ae5ff27346d50⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨471,93298,0xc5874cfa400a01d00c592cd175db0f4a0000000000000000000c3025196ce8858900c329df66a9b6ada0000000000000000000bb814d8df623e4900bd778ba71c366a100cd891f73c72e83100c933115da943eea00cd0744d9e1ba2b000c78c351d19bfc5400cb325ded280e76c00c59aced4701e92400c9270433c2f89f000c3443ae5f825c9900c578dff820314f500bf089011c2e493600bd558a7c36d2b1d00b50af49b914110e0000000000000000000c597a139fa011ba00c5a331170d89d4e0000000000000000000c310fc0191d33ea00c338bb97988c02a0000000000000000000bbcb772ff0ca94e00bd9875a399e06ac00d11f67667c9618e00c93dfb4543e588100cf80f0dbd3dc85600c79a9cc441ecfa700cdbff4f5d2a1a6000c5ab3d8f1291db900cbaf5c54ef0425f00c35336aca06194d00c913867d3e490cb00bf1976671392adf00bff3630cbee8f1a00b527c537afc8020⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1033,94149,0xc1dc2bc67f00886000000000000000000000000000000000000bf5629fbaf9d34f000000000000000000000000000000000000b945e5a09697c8600c9d7055723c20da00c56e864ef73fd1900c93928ae9f7fbf200c3d6067118c571d00c76b56a81b25fdb00c1e6e7844ff0a7200c5602ee50e7f9a000bf7fb40684324d400c1cb7107d11acdf00bb1c48c7b35f64c00b99e961faf3087000b114bbc07a59646000000000000000000000000000000000000c301af86afe5847000000000000000000000000000000000000bf7c4a0a4769d0e000000000000000000000000000000000000b9a8f000d40c1fe00cd585a7f7cbc56500c5876479147d3a100cbc9e34bd39679200c3f7a0f02c8bb4900cb09a1125618fe600c3073174694f52800c9017948a56179700bfa6b6d13c4631c00c54fe35a5ef740900bb4ef2de6a1d85700bd2f187099ebd2300b18970765592f79⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1122,94402,0xc99869d5be2d60e00c1e136ce554e38b00c90ebd9f4edf32700c135f3d4df820a200c73882c0c8141fa00bf4405dc9c6133d00c52a787e83dea1100bbfd7d74c5b176700c172fd19d10afb000b76ce156576e5af00b940026111c481600adabaf8d033944a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,106777,0xbd1227d637045f700bd1b6d9131139a700bd218490bc4a7b900b93bdaba9ccbc2900b96d7d2620b867300b989c517fc2bffd68b1967ed5474291f00b39bdfaa0f159b700b5103ac22ded3a200c5bdeeb55cef86900c11e8d360e7670f00c505833fdfccac600bf43a72dc9d2d7500c30a2adede8811f00bd25aab34e92c1000bfc0ea9f871b1fa00b99bb74d92bb6b300bbeeb18af61705500b538cd1b502c33a00b3cf45147fb197100ab330b1fb0c532e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,105523,0xb946ceabf8d34d000b950af3827bc7ef0000000000000000000b5934330555f81200b5cdb1cf14d41270000000000000000000af2ccd9997ee65a00b113ff26972ed9600c1fbae79032511e00bd430754e7faa1700c12d6c87c2b841000bb72004765c08f500bf38c40d30c2f8300b95791a7d6f364300bd1180780dc09b500b5f497af61f88b100b94861eb7bf545200b1859d36409825200b11ec7f01a3818c00a763d5c2fabc06f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨333,104593,0xb5947413e28733c000000000000000000000000000000000000b30de49601580bc000000000000000000000000000000000000abe25f983eabce600bf2a1269737fa1b00b97a2a8350e5a8a00bd658e83946803100b7b63e75c6d21fa00bb784e9b2f2101000b59d869ee0eaf1c00b94e1678f92ed3e00b32d204d96785c900b593b65487ea40700ad9b3eaad8c976000ad4b2b36ea4167900a37815567a02f27⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨420,104384,0xbb686bba0bfcdee00b5c5ffe3000746200b9b0a155489e20e00b50705fa14d148f00b7c59bbacee61d600b1ec43e652c019400b58ad112c3ac3aa00af548155faf277c00b1bfa911a390a9f00a97e9a7f0c8d79600a95cc3300815bf6009f5e3cb6fa7d797⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨299,105447,0xaf09442fab50a9b00af11f9dc251d6ba00af17b23ef1b2b5b00ab2890f0ce05b9500ab58b739f84b79f00ab74269370227c768a33fe557c345c3b00a565db88352773800a5dc4b9045604ae00b7b715a4ee1dfd800b3109f0f9c46cae00b703fedee4e9e7900b136c5221ff030900b50a7a09065616e00af1b97ec159d71f00b1be5eb2b8f8f4500ab858f57777a96a00add5d0976846db200a71263d66c2f98400a58422eb949ed28009be026c0fcd9bc7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨265,106435,0xab3a53e4996dd2b00ab43c8dc3d3a5820000000000000000000a773d15f224576700a7abb68c7e5b2850000000000000000000a102a741e4a8ade00a1e3818f0bf2d6500b5047b15dd8562100af3fe56113f536b00b332154d06bb4dc00ad6a30bfcadb32100b138fdb6f830b2a00ab4a5f971e3d4a400af0ae1d9b9c5de200a7d0f26162a786000ab32574eefe67c600a3564c44d8794c100a1f8938562c9cc100992b56d598e3ab9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨292,106596,0xa78098a7b1f0abc000000000000000000000000000000000000a3edf753146a3aa0000000000000000000000000000000000009da89f18fde0c0d00b1356cbb83f0a7200ab795a5eab5ad6f00af6bb3ff1433c4400a9ac05028e6a27600ad75c37d69add0800a7894e210fd92fb00ab4224b1a1e9fcf00a514817c55a2b9600a777139a7daff36009f6b89bbfbb15fd009f321909c341b8000954d1874ef79bf1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨384,106762,0xad74326b94913eb00a7c2743e60bbaeb00abb4868e8579aa000a5fd9892e0a085700a9be4b4bcf4668f00a3d03ebb327c1e600a779f16c0f62ccf00a1379e3bc3bbc8d00a3a0b7f28fac7d5009b5663efa72e205009b47740478b7f6700914083b1cf6efac⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨262,107830,0x9ff3836d1c38a8d00a101f878c568a2600a1075d80e59f3e0009d11d889e7088d2009d3de91c6d8569e009d5704a09580eec68952d28bd341f6da009748373c4309e350097b234834ddb9f400a9c23b284e7eee600a50cdafe9f3580b00a904b089dea763300a32b9579c531f7a00a7051739e19f9fc00a10b0a64245cfb700a3ab73c1456e5bd009d66f34c7149778009fb97e49a9df91f0097f3124df7bf89200977833f247eeece008dc82e786359411⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨230,108642,0x9d292f6cabc9569009d32182883d9d800000000000000000000995b0a28342e51c00998e6376074c520000000000000000000091f110a912bfb690093c4f0699ce436b00a709e1d1df382db00a13a8f5b14a798d00a5322fc46626547009f5d0a10e838e8700a332f77f7ab1a50009d384d38fa2fff800a10106fcd8b80b80099b0966aa37e45a009d23312e362447300953d32b1dbd65920093f38dbd6fb9482008b2311bb0076f86⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,108571,0x996e6719e16b4f300000000000000000000000000000000000095d28a7d6ee2b4c0000000000000000000000000000000000008f9dad86bee3fcb00a33bb6da68f9c1e009d738c2c6332b8500a16c8ae55a37147009b9e1ad69a5edf3009f706c2d90e9b100099769fba84f959f009d3905e46bce64900970487eaf20cdd5009969a016855a67600915993eb274c9660091338a5685f27e400874a10ce5043611⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108520,0x9f7cfea6fa852be0099bdabfb5a21976009db7e6ff77ea32f0097f095fbefbc472009bbb848aae7eea10095bed97e1c0fcf00099739f1b8181c8500932a5cd2c89937300959923d87b38892008d50186b2304542008d4f6de42543e6e00832de90da70d7a5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109113,0x91d8029cae782b40091e725f2612cd1c0091f140267fc74cd008f00dd3fa17e3c6008f298eb20780378008f408fe4b7227a10085887dc18b9efa5008923c4771e106c9008984c96ab97f25c009bbdd7df6b70bb7009703c121221cbe80099fd8004363036b00951daa1ffab2f230097f8411dbf80b9a0091f7f0d0be7e4e600959841e34c6d4ef008f4f04f7d0b0dcc0091a0bbc25c077580089c25223a8725b20087b52a0d41ffc99007b2c749ecc4453a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109714,0x8f03e7592dba730008f0c1cc23c71b0600000000000000000008b200828bfc3998008b4f59e2111a92a0000000000000000000814dcba3fe70ffd00852d72b13eba4590097ea17af79c71cb00931c84cac3d15fa009716a2e9c5b76b90091378b93cbb7a0c0095132d60d4c9730008f11c0101f392cd0091c2d5796b55ce7008b6e642ae5e807a008de410eb0636dcb0085d30a0af330eea007fc6de1124a9aae0073551cebbe554d0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109905,0x8b20540492be030000000000000000000000000000000000000874b192150510280000000000000000000000000000000000007d4da1e7cb4c3ff00950b02802ac2d94008f35c590c1b179f00932efa9620e08d4008d5277b772ac2c200912a3868b760504008b277a371bde9a7008de3c862e38ba2a00877b6a792726dcf0089f1fd97a3db91a00815fdff441c17730077548da935cb5f200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110662,0x911f3479e8f8c4e008b4c3d09382d7a1008f428e76a855ba00089663701da77d53008d367e382e3fa4e00872e09e333f05de0089dd22b26172651008356fc31b481df60085a0638f1f8f429007983bddb81f9fc40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113027,0x81f00ac08a6de24008305fc657a8dfa300830de495a2f7911007d57bd0a75b5043007dcc9920b0a1b02007f0310b0675f61c006fdf1c1867b0c86007524f08b44e0d0500759106cb24b7c1e008d27fce8922f1e70087535585f6cb4c5008b42ea0a9d19fd2008560c80abe7cd1b008925b5c8a5fa37e00831347d342bb35e008592e0a250b502f007f153cfd16d14d7007febb4ed83df8d50075d0ed4481630520000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116321,0x7dadbc179640cb2007dc5485bd3899540000000000000000000790d25111b0b02c0079785d520cef63700000000000000000006b68e2c213f56c400712e11f7f23a57c0089192f69056349600833e64fc427b132008728fbf92f05a9a00813efc27a98a58200850295d0169d3b0007dd4e27b0239a6c0081544a8a99f1fa50079ba5efe10c6cf9007bbeccc4f3139a30071df6b0346044a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119015,0x79717678f18ce8300000000000000000000000000000000000073f3c4f840cf3fb00000000000000000000000000000000000067742256b5283710083f35f82da3527c007f17e8d94df96220083016a76f52e8c0007d1112e515278a1007fb3612b8cb4a14007982763fa81cd4d007d17d4d5a952acb007555c50b288a39e007785a55de928f6c006d691e33bc291c70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121057,0x7fa69edbc3b5bb80079d638efc21f07f007daba1954210bfd0077c11d84104fc74007b604856d9ade93007531f0926d701620077b35c3cda13fc4006fd22e122d27f820073232c28ae239690063bce0b8894ac530000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 481772083556867476577343211593271240975709982499873650980937569

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
