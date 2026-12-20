import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,31⟩
def factors := Factors.ofNum 4263 5128 4421

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨46,65538,0xd5d41a287cfc72b00d5d4d88bf1688c50000000000000000000d72f00f574d22c500d731950179c8e570000000000000000000d7517e17203c07300d7654dec9d024a400d9109f04b81f8ba00d508ec3c5bb6dc000d96be4928d9860500d561c2f7dc211a300d9e53d8e6bac7bf00d5d55a41ce9eaf700db42bc06f62035c00d73337d90f66b9900dba5a51ec3bb23400d7716dedc91bda600dbc43ef9d1b885100d30b844987cbe0e0000000000000000000d7203ad130c75d200d720b1fef2680830000000000000000000d774dbbcc9fc75a00d7781615d6335850000000000000000000d79dbdabc0d8c5600d7b68b5e878efc600d5745ec408ebcbf00d5467300185132a00d5f0fe4e01d174800d5b3d180abd3b4f00d74b38beb04074c00d72103310a212bb00d7b8017bfc9960e00d77a2274bd0370700d91d8a926e256f500d7c5b96fff44fd400d91ede8ee53f88c00d31f5c66acc36dd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨59,65538,0xd737f893166c704000000000000000000000000000000000000d718c3f48d687f1000000000000000000000000000000000000d51aff663a43eca00db34c2f169e0d2b00d71bdf697d8d6de00db4ff0d288a0f2000d732e8e0b9d734c00db5fb02876ba0d800d738ee064f2db6b00db563f3fd2348a800d71d14f90006b9000db1049b63d2349d00d545fc05c69a54300d7447ec76d67e6600cf8b69d5c60ab1c000000000000000000000000000000000000d780240681ebf9a000000000000000000000000000000000000d75944a8320c03a000000000000000000000000000000000000d5585e7ac7104a900d7aaca60ca961ec00d75dd0f450357b200d7d0f914df809e500d77a1f0cd63dfb500d7e780bd601408200d78157514279f2400d7db8146c0d7d1200d75eac16438b1b400d7799340c815b2d00d58e2fc0864277400d3ac7c35089c92300cfd6507fece5320⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨167,68808,0xd7c7b8418b2205500d763422a536edc900d7a8e329e8591aa00d7458333ae8d82000d7720dcdb4c97bb00d70ceda5f553daa00d7214bad714d92f00d5776ff58ed92fc00d55e0404f1f247700d33ab6c6ff072e700d11f837828e759500cba1d990a1baea8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨347,75731,0xd508061ec0da1ed00d50cc8354b291ce00d50fe836ac607cc00d312380535d02a400d32cc36f3c17cec00d33be35e690285f00cd0523325c7e11200cf3610b524cb14600cf977cb95950fdc00db116e54134b5a600d5cf1d739601a7b00d9ca59da3bf45fb00d57c7fb4a1512f900d960558845124ef00d51209407b522fa00d7daf2b66a72d9000d3457c5c04644df00d5da3beb35602b100cfd31c38bd425c000cfc638276c561ae00c72fdbd2a0e121900d5062bff71874b500d50aee15fbd649600d50e0e175d0da9400d30fc1d47be5c3a00d32a4d3e822d68200d3396d2daf181f500cbf6e42f15fc59400cf313827bc0b22100cf92a42bf0910b700d780170ce7d1f7500d5cc36ed265d8f000d7431f6cb65475900d57a1519bd1bbee00d5f233610b09f6200d5102f212bff5c200d551449078cbb5c00d343062b4a79e7400d351d426a0d678800cfce43ab548269c00cd2e39b275fb83400c71ed29095ae0b4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨507,80667,0xd1cc20d344ebd6b00d1d40c875c2088b0000000000000000000cfba8c0bcac286600cfe23d113982cb60000000000000000000c9a89c75cfb54d800cba535402b5a23a00d91a1172a92e87200d3d2b589841d2c000d7baeb523403f2800d36613f59692e1200d73be2d9347852d00d1d98663aa18bf800d587d416c510f1200cffc65ede4bf94800d35f45fe934af8a00cd26c9dae77357400cbac1b480dc2eeb00c37cf84314f603a0000000000000000000d1c4c2a70e3258000d1cca36459dd81d0000000000000000000cfb0e3607dba0b600cfd861e01f567980000000000000000000c9842579f60ec1d00cb917ba5c5c632b00d58df343944101800d3cc82044be6c1c00d539bfc69b899c300d36112dca64a41a00d3c0d1c4c53516000d1d215c867a917d00d317a3b8dede18800cff26aad76fb4cc00cff75961ec3467a00cd1c78203bfbde700c9289018252ceca00c3383874b44e0ce⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨484,84206,0xcf686ea333ff7f4000000000000000000000000000000000000cd4a36e0948e019000000000000000000000000000000000000c77286d9bb47ec800d5f0972916bf56600d1943f5323194db00d574ae6977bc7d300d12785d7e68d33700d3f68895b52a30900cf6da149cb5a17700d321ed12c12beef00cd63b8315d16dfd00cfd01095b493e0800c9431fbe571487000c90c46908de378400bf91fec714cbbbf000000000000000000000000000000000000cf5deaa6be790db000000000000000000000000000000000000cd3cd735b6b9ec5000000000000000000000000000000000000c74536a3514b66e00d35f550f2fb88de00d18b19c662b5d5e00d308e5ec96e344a00d1203dca2b7208d00d1665dac14ea87700cf630c4425ca7a600cf9fc5277825d8d00cd56077e1bd21f500cd4ea97fe34f89500c929e824413f44b00c576229f76b42fc00bf3e76a8b7db9a6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨420,87285,0xd1142b203f7683a00cf2d85fee026b8b00cf90fb6117a6b9400cda4c82f5c373a200cf01b26b04f4c2300cbe42b6d1f4ecb000cd162f48952bfba00c99f8c169d18e3300c98c2566063ef4100c507eaefe713bc600c1b83c35c50c85500bb14579f03a91f2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨285,90355,0xc91ade3cd076d9200c9236f3e326b5ed00c9290f8bd262d5600c570574cc371d5400c5ab1a1afe4e27000c5cc954a747de5684bdbdde6fae3225300bffbacaad16da9a00c14f88eb531a11d00d1083474831281300cba218aa8605bec00cf6d874be2096f100cb1713b7ecf0db000cdb8319081b1d7300c92ce4d0ab9074300cbafc9199c178b400c5e1d441fb8483100c904de2ed5a59f200c18188d1d75d0b300bfeae5170152b7100b7a1a313857f4a200c91b91ad469406b00c92422aea8888c600c929c2fc488002f00c571a31fb78471900c5ac65edf260c3200c5cde11d689081884bdc5bce7bb5465000bffe48efef796e800c150d70de21ff4300cf51ebf8e88ee4800cba2f995d130cfd00cdd65efd279c0eb00cb17abc558a83c800cd1ca9c285dc58700c92d984121ada1c00cb1a06fdd59fd6e00c5e32014ef971f400c75c648d47bd95100c182d6f46662ed900bf44a58db38fed700b7a5ab6f00ad54b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨379,92655,0xc55aafc55b1d79a00c5647ef3a9dee9c0000000000000000000c1d7f30a06ff8e600c30e56b5cf6316a0000000000000000000bb87d256baeb57400bd66a13ae94ca9400cd52aa63fc18fae00c9093be2d9952e000cbc9392e874a5da00c7594e5ee4af6ba00cb0d16b2c772d0500c56b5287937047400c90758063fc485b00c32538bd9a4d11a00c55a00241ba614600bdf2a86be48a18100bd65243ec92a3f300b523f6e123c83f00000000000000000000c563b6f48e26be700c56d8a4923e39300000000000000000000c1e803809d1d3f300c3166c3e38e81880000000000000000000bb9ff204e94122200bd7815c3ef3a70300cf7d545b149b20500c90f524b09b7c1f00cf01695151eabe000c76149ec02fc69600cd2efccecd1307000c57460b0c6639c900cb2884dd094d07a00c32d56b6c80579700c78596a8a821c0700bf022df8d9bca4000bf92220fb201d1c00b51e85afe85484d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨802,93501,0xc1b1bded1fe3456000000000000000000000000000000000000bf41005785bb020000000000000000000000000000000000000b95268a36034ed000c9a143c5ad5390400c5458f5179ed4ce00c917a88bd29e00800c3a54f273d1bcc600c74848449c0f08b00c1bb19bf99276b800c54385ea108568c00bf65ad80f0aff2c00c1b243668e4acad00bb177742bf3c89000b9c1f351b6823c200b134f9779b2547a000000000000000000000000000000000000c1c94f99a64f5d9000000000000000000000000000000000000bf582b0e6460e0a000000000000000000000000000000000000b987d7f252d226c00cbd5d48f546957600c5547163b894b9900cb3ae3876fe668000c3b96a39a5fe84c00c971a35f40b7ed900c1d2d17bacedb8f00c76c4788cd1a37100bf7d4a5ffb471d700c3e8f86439b7b6d00bb365cdc574ee4200bbfaa238c1c024300b19395e31ac342b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨888,93723,0xc91ead2744d9a7c00c1aa3a415cc83b600c77f5087836ba5800c1146f3dc080e9100c5c006f9494a89b00bf241553429bbb200c3b3e76c65f25cc00bbd2d25f50502b200c11877e71563ed600b756b351225b8bf00b9143321195458800adbde1f16c12f1d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98854,0xbb7e9dd948ab3e500bb8a44cad41320900bb91ebe77fad72400b7ea6c1d80b406300b918f691f6eade100b92d558c0592a2d00b16af920b3ef1c600b3699fe99daf29b00b3d80907614d7ad00c3e71b95859ee8a00bf4e337057e0d1100c334b2e74fbb48f00bd98e1bd3a7bee400c156198251515ec00bb9722a25918f2900bf3b7aeece3869e00b93a42c8c3277c900bb822c694f988ed00b50dcdc1f2d07a000b3ad4fd635e9c5600ab4c9d2b3f4fb0a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99777,0xb7eb34c1f61320200b7f87fccdb5a4dc0000000000000000000b54d8d5d67de21c00b5790f67a52d5f90000000000000000000af20436d24bef1600b100b9e4731c94700c139678e54f517900bba6e2bb72837d000bf8a4e700a58ba300bb013a2fa8b7d3c00bdb4cd1335de90c00b900e01d06d1c9900bb9a5374098aad200b595faa1daa1aa200b90d606876d079f00b1611905cccb91800b12027ec0a89edc00a79ec39125aac3b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨380,99898,0xb543fa4ff35dae4000000000000000000000000000000000000b1d6dc8d0c9b90b000000000000000000000000000000000000abee43f49ee77a100bd93a06d590d51c00b90e09e79483b6f00bbfbffe9d5400ac00b7491264d9ab88400bb1a81e9c48776100b54a7ccec5e86de00b90b0a1b442be8500b3038890913aabb00b55e51db3da3f3d00ad91572d1eaa9e400ad6b373e58776bf00a3d902ec7e1dc42⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100224,0xbb076a41b705cd000b55cc84425b2a5c00b94a149e080d17600b3a6d69723884ab00b76c07cd5ce2bc300b1a35b9f47a257d00b550a092871d8cf00af3a0bdec49bb1d00b1a05e059463bfc00a99b33f2d4a1c1600a9a4c2c02a652d7009fe5ba2581a3e56⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,101466,0xade4d2c43e78b8100adf3a9a8a9c695600adfd68a9a18948500ab28ff014ca6d2100ab55677b119d84c00ab6eb515443593d84a38e2cbf90aa00900a59a41c9fbbe23b00a70cc61d2b7fa8400b757e94c6cd8f8100b1c016ed415b25800b5a8702951dfe3d00b10ad981c09122400b3c953347fd4d3f00af02063ef96a96000b197dbc4ec36ea200ab7ec389885ee9800adda0ad7e83ac4f00a733b9b3293d59c00a5f21ee2c45ce81009d681318d1880c8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,102477,0xab32b48841fd83900ab3b2438da734d30000000000000000000a78ea903c31afa300a7c418159ee6a800000000000000000000a14d8cd1e95c58900a326681178fb5cf00b3b44d0de33be4600af18dc8a8d269ea00b30b049d033006b00ad4c21fc961759900b11ef7b43dcfeaa00ab41036a3e68e0300af044afaaff4c1d00a7e7a0f858cbc7500ab471517af858f600a394e27a9ae31f200a3585148060b1740099d84366edb0453⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,102658,0xa78fd2ab6bd36b9000000000000000000000000000000000000a518371f9fa88360000000000000000000000000000000000009f21168edf398c800b1153a823bf227e00ab621c823a7220900af5352801555ff300a9a35aad8835f7c00ad6e42b2712871c00a798019c0566d2200ab4f3cb3a15394800a535898bd62816500a7a908cb3ec9ff7009fd087c365e4d14009fb53ec52cf5b380097124ef611db801⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102899,0xad654d1cef25a3a00a7c4088d58be2da00abb3fe64e0d492000a70ab88f20714cb00a9d3cbe7b253f0200a50123b7b84858000a7a4c46492fc8f100a176708be671e7500a3fb78aa2fbd9e1009be492ab8bdf750009d00d532611f37c00932036b5490878f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,103974,0xa1293cfe79b7e4900a1325660a2121ad00a138503ff850cad009d658fdc404b23d009d9a82925ca27ff009db8addc80d3f188495e1fb96c067f5e0097e95b7069984e200993fae19ea4021b00a9ce76a5836aa5800a5204c3db7e2b4a00a9168994c15ff7600a34f2117461facb00a724f8351bae08500a13c628aad74ff600a3fee61924f8de3009dcbd2c8b3468a500a1240e32634a5ed00996d94e50558982009936b36b0d8c3c0008fb10549b9f752e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,104779,0x9d79e52b2f43484009d843d727e62a2c000000000000000000099e40e9e80bee9e009b12058d53830f900000000000000000009398455dce17748009562f3149a83e6300a72463042d658ad00a168c393d12fcbb00a55e2a10c443963009fa17fb2ff56a8800a3708356b0be7d4009d8b70b6747ede400a147f004fa9b992009b274b2aad36b0e009d9616b2f56e6200095e5b231db20eed0095b13ddfb163889008d1f1df6c67a07d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104778,0x99efed3737506df0000000000000000000000000000000000009756ed4a08a1b820000000000000000000000000000000000009163f7b04ae571a00a3741323c4fa381009dc8082851012be00a1be669ad470d73009d08c2999b5240a009fd8cbdb41bf6050099f9fd5eeff0131009da9613233110e200977a358954fa2eb009b0a208f566bad500931a4defb10b2510093158712fc064ae008951956ed037cd5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104896,0x9fe180988f35241009b248e994aa31f7009f20507fb94639e009952f1131d103c6009d2ff31063f5cc400974168f3d3da037009b0d256ae2665a80093ce25bc508fdf70097412108447ace3008f2bd799799cf7e008f49416e5932c1500854c90c3e4b3f76⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105568,0x937a6c9e770c3c70093855011e01578f00938c94463d16374008fcc278aca22db800910597ccccc417800911768d2cf7210100893090d4bc2a092008b450a3518ed3ca008b9b9819ea21ef8009d34c9c77d0cf4400977646e3b55a1bf009b6e8d6a306f21a0095ace22db6d691e00997ce8914c9da340093916428fb11bab0097490c5c850ba490091229b34798ae1a009378a4f3a719f04008bd27da4bf5fdef008b7640ed709eb8c0081f609cb4126f69⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105804,0x8fe6597bdde03c5008ff3074642d6d1d00000000000000000008d3c03af9c3f3a2008d63097502aec02000000000000000000087089843f90883e0087dd90bcb6e257b009982524f15fad770093d3d0dfe4789e30097ca919fa69529500930c750ddd5c6440095dfe38fb35f44c008ffbb7170185ce40093a9f0062bdbe3d008d7c91c00b4e7ee00910942115b3b40a00893e8285066edac00890951208a62c73007f54c4b51e256b8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105224,0x8d35266c534277800000000000000000000000000000000000089a9ab09a0d5a59000000000000000000000000000000000000837b603b013ddc40095d8cfec5526db400911e75e12a87d0e00951a1145ad5baf2008f4ae5795dd6bdb00932989269c70138008d3b4ccf3d6134d00910aa439835d8b90089d54695fb18da4008d4ad38fc1e201c00855166c1df6bfc10083d921a2e3da97f007774a4aede0c7f4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105154,0x9318e487a7205e3008d540fc74b70dde00914e8ad16bfd8b6008b878b60d5ccfd6008f5d95ac263bf7100896e71b82d9cd87008d3012085c5b77e0085fb8ac76a9b7cd008954d3c28952e90007fdcd46095527fb007d12870026d700400710b8fe6aa98e7f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106515,0x8566e3fbfd7fed9008577d55427ed5050085816d25af0b37500815d08cbfa255280081b37f642b59cf00081de10aacbaeb5c007739a7a483a4c5a007b6d02bb1bd6809007bf1ee8774181b6008f461929ebea777008988a7913c256e6008d7cf8bd25bc6a10087b93c4c9d61097008b7eed73d1b96a9008587f67df95fdf20089354030559a11a0081f8f50a853f2930085246d599ca679d007d2041c5c99f436007503e516537f44c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108565,0x8178ec6a1941444008188b8b13c1b80300000000000000000007d70fc442e6e643007dc83c41bac3ff1000000000000000000071d8842a183966600777863398f0d189008b650e679b191dc0085aa822970dcade0089989767409025f0083d47bc9a5b748f008790c7ca29048e00081933794a083ba600853f5bb2da24532007dfe136d6102e940081411b5a5ebe8e6007929a20bab0f7330000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109913,0x7d8c7393bb1ed3e00000000000000000000000000000000000079a0e5850b31b450000000000000000000000000000000000006de73e77a1285d400877712dca84c5e00081bdb264653c0ab0085a7f893e0457de007fe35bf0507f55000839a8602e472a44007d996e9775c9b6c008143c536c1705be0079f39718f823281007d43b037b05caa70073c1f6758fb42440000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111022,0x837f467d70c7d28007dc5802e26047280081abf6f4835361a007be4bd3e1becd7a007f95ac053d02d4600798da6aaa36b1e7007d31748cff91f210075add0dc249d552007909a126dc93b6c006b233e9895e2e350000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 117271239336421969951414602867436839681622078345238329049981177

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
