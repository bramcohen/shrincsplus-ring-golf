import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,27⟩
def factors := Factors.ofNum 5217 9570 5878

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨474,65538,0xd5c25cacfdf026e00d5c31b10725c4080000000000000000000d722a0a942a86e800d72534b5479f27a0000000000000000000d73eb10a8e22e1300d75280e00ae924400d90676afd8c55fe00d3fe3afcc916c1700d95e518975d0c5f00d554a473dfdf42700d9d2e5f77ca7d7d00d5c39cc64f9263a00db35f69ede7384100d726d78cdd3cfbc00db9256f5ed5da5800d75ea0e13702b4600dba121a2c2dfa1300d102d910a1e50ba0000000000000000000d904c10dd9d8dac00d9053042e1719f00000000000000000000d950591ce38d44e00d9535c302e19be80000000000000000000d96ff3f92848c5500d98718f47e5c22100d74e841cd4c89a300d72797b8875f44a00d7be737bd42877d00d78a96fa9b0518a00d9296117b2dda3b00d9057c06a3cfa6400d98a4c945abef1600d955457c27526f200d9fc47ffcff244e00d9954317dcf0bf000d9ea9cb4c13e94500d1fd67125a2e9a9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨609,65538,0xd7198922e9e1bf2000000000000000000000000000000000000d5ec27bb9a8b6df000000000000000000000000000000000000d39fb1f09d860a200db1bb998220b78d00d704ab21091cff800db33377d169ef6200d718452d7700a7700db3ea54054c759c00d71a75a485b3c6d00db2ff4d1170f2bb00d5f4792d3acc76200d9c70c83a7cf54700d3f21fe22af5d2600d5181a96cf68cd400cbf55b84d2558b0000000000000000000000000000000000000d945fb05098b081000000000000000000000000000000000000d91ca86f677ced2000000000000000000000000000000000000d5dcfe4ffa277a300d96e063a2c73e4c00d92e08077717afd00d98ce8e06a2e1e500d944a990badef9900d99c62543df1f2300d9470f4f32a314300d98a7661abf5ada00d9218441ce1fe9700d926f467a6b414900d71ea4effcb8f0000d357ea816f8545e00cf18da00901c788⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨487,69640,0xd97079b00c3c4b200d91ecfef82d0f7100d951f4a14e39b5e00d901c6b33ce923200d91e4e00b23585100d79af61eb39386600d7a9413073bf0e300d709ee6d5eface300d5c7646980d74c800d35be89ec5aa7b600cf4f31084d17e0400c96eee6ae124a31⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,77563,0xd55d38aa9c8a90600d5647e14d518c6100d569449aff581b700d33e07a1ec70ab000d363a2585eb836700d3790f83c66599a46cb729dc6c12ac9400cf1eccacb8421e400cf8a7f42304887c00db91f20d20c834700d7518ace6e6377400db470e9e91ff86c00d70c23d75db238200d9e07df14c25efd00d56c8580bfe566300d92ccc26603ce9000d386a834e73fb2900d7039abdf54848200cfcc68af71ed70b00cdcdb6472b6e15d00c55615fcd6e63f300d55df10a32b240500d56536746b4075f00d569fcfa957fcb700d33eec180e999db00d36486ce80e129200d379f3f9e88e8c746cb7c9001089967200cf204a75ccce2a900cf8bfd0b44d493f00db07dd209578d2d00d7522317f80a86000d9af4e4f5d1a7a900d70ca076c181a0a00d93e05c745768d300d56d3de0560d16400d790a7c9fd36a9300d3878cab0968a5400d55cad08b39634700cfcde67886797d000cd288678c3853df00c55b481f4ce07b1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,83164,0xd30911a34781c3d00d30e7e6259e7e140000000000000000000cfc2d003062e26700cff564e207c884c0000000000000000000c9187aa8c32275a00cb5eec436cdc8ea00d96ed5ecdc443de00d52c0a263df22b400d915cb771fae49d00d3ba2d93ea0c21100d7787cdda9050f300d312401d5c093db00d5b25786089190500d10b6f49edb006c00d35a723788b817300cd073ffb8a45ce400c9f333a24a4727600c17d6f5dfccae980000000000000000000d30a2d38dca0bae00d30f9c19ad5b33f0000000000000000000cfc512315101c5400cff7b9612f1e1470000000000000000000c91d3b3b457580100cb616fdcf6a2af500d7e3f90efb9e1f300d52d278a04abfde00d77049d745f953100d3bbdfc1f0654a200d5f4e4db5da6f6200d3135f487f32c8e00d52298e7eaa7a5a00d10c9f59326a36100d1d2b8795f69f7800cd08a5c47796ddc00c9524d6a2dc996300c17cb77340ff727⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨609,86769,0xcf71103f9809967000000000000000000000000000000000000cd3037b140b75bc000000000000000000000000000000000000c5c8308d75559ee00d71cdd7633a0e1d00d1ca4f8c97d9dbb00d59cb0f25d0824400d1422c2b2ddce1600d50923bef542c8600cf776501a9fc66600d31e91e5c57405400cd4dd798ea09ccd00cf9c279679ee4b600c7ec3d86a1110a400c718f0423f1d68300bd691e42eed8c47000000000000000000000000000000000000cf73577d3ffd07e000000000000000000000000000000000000cd32485917868e9000000000000000000000000000000000000c5ce1f72ed8561700d578f2e9a2846df00d1ccf0ae0900bb900d5127b0f9a6bd7400d144103f7df8ede00d361fe6c508253a00cf79b18fe0b42c500d18107e1aa0a0f100cd4ffd88ec1c98b00cf173189d06e6ac00c7efcf7c2852c1d00c58046893b3debd00bd6100222a8c635⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨662,89629,0xd307a5b5ebdf1a500cf3e21d9e92360a00d17277670b115b900cdada26019a379e00cfc6a730c2e890200cbd5d8127c43e7500cdcb2e4a87449be00c972bbd4e0cef9300cb2087401a279e300c3675246d926d0300c177fa3157b3e8d00b906eebf35f41ea⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨543,92616,0xc7ec73f9bff4c5500c7fd143693402ac00c903ffcb4d71c1900c51c11ce64fb59600c5507e5d08891ab00c56e5d36bba6dfe46bbdb728a8d508c700bf3b378f89c226900bfaa7290645b88100cffe18450127c4800cb8fab36b3e8abd00cf56e3e81a0ccfa00cb02426d43dd31400cd8bfc164b2dad500c907b80781b584f00cb6c3a5fb5c998900c58151a17fa852700c77dc7cc1308fdf00bfee8580c87560000bdd84537fe65ca300b554f472a924c0200c7f0b44f30511fd00c900aa4601ce42b00c9061ff6059feed00c51fc42f0047c4500c55430bda3d585a00c5720f9756f34ac46bbffe2d41145f6200bf4146fa0ec809400bfb081fae9616ab00cfe42a2862b661b00cb9275e00f284e000cf47a107e10b16d00cb041dbef6a6c4400cd7c82141af947c00c909d83239e3b2300cb621bd20248b4a00c58504021af4bd500c77ea00e69f579600bff494eb4d7b42b00bdd2df509a705ba00b55ddf99ab1134c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨540,95083,0xc50eb248b738d6700c5178fcb39290d10000000000000000000c141120a9fdb23700c17ad0b42c060270000000000000000000b96ea69119fab8500bb90d0917ccaf7700cd2842f1abc372f00c7cb384abd399ed00cb83dfd7a6816b400c720959e9d6b32600c9b3f4a9ba8526500c51dbda2d3ee4c000c78dd98dc98a39900c1a1611877366a700c3caa79c9b82ed400bd24de0b193100e00bb28651a2c4b5ea00b197c7522d1e8490000000000000000000c51952306f94f5b00c5223c4866a9b330000000000000000000c1532f9eb58745200c18d3a275e1e6740000000000000000046b9d0d8eb27f025500bbb4c7f5ea5ab2c00cfee3a2d4899bcf00c7da00ff9f986cd00cf43874d581a23100c72a37c3f902afe00cd6ba22b325bdf800c52872b2c3591fe00cb4bd95e8c0313500c1b3fab0df02b2c00c77e911e58968cf00bd376bf7a9014c100bdee7328f9847b800b1d7646c6c4a547⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1204,96203,0xc12f68f056ab9fc000000000000000000000000000000000000bd8a7095e13380b000000000000000000000000000000000000b723719f1a861bd00c948dfae357f90900c3fb444836bf85100c7aa3e5a0588db000c33bd337cde435d00c5dc0bba0d35c6200c13732459289e4000c3b487223c5c1b800bdc43b421af38e400c10345dc178844000b91db1fc3699d3800b744e01f6e4c2bf00ad90542bee8f76f000000000000000000000000000000000000c1466668b48de00000000000000000000000000000000000000bdb43d949c87736000000000000000000000000000000000000b78c23c712044eb00cd1250d2c70f8f000c50d2218d61df2500cb638852066dcef00c350543b8a4ae7100c98d12a807d4c2500c14e5f97aeb33f400c76c1c574668b4000bdef2aa772675e100c3b085ba7901c1d00b94f4340e22d5a400bb0efb113777f9000af1b4227ef67541⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1349,96624,0xc92bcd34c6328ed00c12f959d05d27c500c782cc20e4b8fc500bf7b039f94c69d900c5ad0d184f6bcc900bd77e1e6de720f600c382ec2164be07900bb0e2640971e93f00bfb3ea8c6baca0200b54008a9e8e0b4000b708abd47156c7700ab0eec73741d715⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨781,115637,0xbb6243e910be42400bb7001c1af42fa500bb79082d6532beb00b7596386b9d3e7700b7975c508cc71cb00b7baabdac8ac72046af2c75e1c5967a300b166610c189d59900b1e48fa624d00ed00c580d18f5f4411300bfcbc5237ac42e100c39ef576f0d653000bddad3d7eddf56100c17d9dec8b967cc00bb7f2e4062a0e3100bf1cea04f9e4b7800b7d11405c5d999500bb07561a6c172a200b318e48e181e0fb00b140dd0b0b40c3a00a74a3a61285e627⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,113096,0xb77912f34cb6c2d00b786823688f110e0000000000000000000b38b9839027564200b3d09fdd580ff170000000000000000000ab96a9dbaf158fc00adb9448eafb8e2800c17ded64f8c0a4300bbc441794942d5f00bfa5253141ed30900b9de83c456f251b00bd8f39f8ca95b0900b78fe4463745a6500bb392463c41771700b3feb313ae903c700b742924b130cbd700af4598cbe7a9b8f00ad5a029126400b800a36ac9b56d8d92d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨315,111464,0xb3a570c2f1215ac000000000000000000000000000000000000afe65801dbb981f000000000000000000000000000000000000a934378c8c1f47000bd8c300018b65c100b7d4d3a68c7147800bbbbf6351d4f10600b5f92915ff0068200b9ae22245cf8f6500b3b0b7d16f5466700b759cede98d508800b11603b1c2e543700b36c5d666c7dd2700ab338094adb44a900a97c554d75ddf51009f55d62f3855cf5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,110777,0xb9ab90257f5578600b3f77ca989564cb00b7e1902ea40196200b31082e963225c500b5d33890d91da8400afd168321f15ada00b37198dcee6d87d00ad1a5ede71fffc200af6b96fdaec61fb00a5d108fa601bb5000a56ec10774305a3009b117cfb36d1902⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,111612,0xabc00bf276ecbd400abd083fd93dc3d000abdb54f79e6092a00a7abe5831efbfea00a7fbc1231db84f100a914a0d16130e5e469f2f7b2488cfc4200a192cee913ef0c300a31161aeab94c8f00b5d2ff7b169d5c300b10fde8caa094fb00b50401178b0e66700af21fc8856ff82300b1ed36988f29cd600abe2b373dac0a4a00af74fca1fe707f800a92310ad7a64a0700ab4860d373ad0e500a33d6eafc6f9f3600a1548e9db18036200976511110653128⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,112648,0xa7dce9150b3f10200a7ed8de222bf99a0000000000000000000a3ddd8adfe104d800a51ab60e02866b300000000000000000009bc9c06c81fee23009df8b32a8eaa9d300b1f2f6f1843cbbf00ad1f3e7746e1e8800b11392a825f98d000ab3027933f51e1f00af048935ff5df0f00a7f92b58a32a41e00ab9149eb39fca2800a537f5f3e75f92d00a788dae8e99de70009f7386e27a088ac009d9a811e60226ae0093a351eeaeb4eec⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨281,112879,0xa507215fd616b59000000000000000000000000000000000000a122a557be54a3d00000000000000000000000000000000000099653abffd2492b00af0a38fddd04e1a00a9305add67b3e7300ad26053202eabad00a742c184582c02200ab1771dcd3ab65100a50e316916ea7d100a7b4a8f6f3ddc2600a14e3cf90c7196200a3b9a4e3a7e6daa009b63ca4cb0467940099cfa7740a27cb3008f9314f60316f0e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112994,0xab1f443f694bbe000a54611ab9af540a00a93cd51ce81891d00a35944a3b2202f300a72c16bfeff689700a11f16f1362f10b00a3cdb1f43da6f50009d5109c1b06edd6009fb96f991aec676009710910a957bcd40095b0707e1981ddf008b32cd4442afb85⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113745,0x9d1548369846f1b009d1f0204b4f2a3a009d257f96d2ec36e0099098bc481109a30099378395de579f5009951802d1008969008f8f50503231fae009300decd1dfa45900934f8d1137df91300a733cde696f96eb00a15c6bc4812e54100a5502b48053cd74009f6c41051bd880600a338ba341fa1712009d29cbeef0bae43009fcff15610e8d2f009961d5017a670dc009b9518b53d113f50093817434f7f65c0009187e17b2eb6d860087afbdc958d7efb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114158,0x991f57c7ce56af00099294f4d7a62c660000000000000000000951d177b4308165009550aae477004f100000000000000000008baa773fd94ab2a008f21312a579512a00a33b4cd133ddb5a009d63ca22c4b2a4200a1573067eeda0a0009b731e60603849d009f3fe823d32b6a20099302b69985155a009be5b97187f7d840095728d3593bec350097d44ea7ae74318008fab269c8b40274008d2a939424bed91007dbf61b3533ab82⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113944,0x952c621c6d0c4a9000000000000000000000000000000000000913fc7d6b587fe900000000000000000000000000000000000087bd2fff766fcf0009f3cec9bd99786b00996576e648d513f009d59e9cb1cea892009776657156c8845009b44670354980b4009534a54d8783deb0097f1a851c5f77130091730fe23c5e6280093e300b1e9be5d8008b56ca5b7dd5e1900836c1e3dcef8503007592a9afb4ad128⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113967,0x9b3f33c273aa51d009567fcfae54a99900995ba9fe7d6e90e009377b0c130b8cdb00974319fa9fdef3f00913061f286e826a0093dfc969885ce19008d4cf4e65458ca4008f9de33c11728420085039bfa561449e007998a437739aa0d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115440,0x8bef8adb983ff66008d05d8317ed36d0008d0dd0171b2162b008762f6c8939bc1c0087d468287939d1f00890620e2babad97007b40c8b93236e49007f88454f0946ba600810c810c191e14600973b2066cab43c30091617032766451a009550b1cd71dcff9008f67b3f7f8e567a00932c0f898a74959008d133e08ddc8ffa008f97c1b350d433a008917c52843c55ac008b0a9a8a3e0d83e00813749bb5fe40e80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117725,0x87b6faae75408350087ce98abc42a2ef0000000000000000000832b381a1183084008395153ed7f72ed000000000000000000075e3419ef233596007b947f50f86cff600932625f59378959008d471e8cb95ced200913383dd4c9792b008b44d2af3bbf50d008f0a8c09872021e0087de3dfd172445e008b6394dd7dd474c0083d64893ccfcfe70085fd981292dc9f9007d40fd8fdd390f20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119438,0x83881fc2f1931750000000000000000000000000000000000007f2649888e42dce00000000000000000000000000000000000071f2519ef33c1a0008f06d042773d6b30089226e760e20a46008d0ebdcf5d406f900871be3f670949780089cddf37194c7bd00839950aafd2f02d008731b55e93576d2007f82c75e2fa62820081d02da7399097b0077e39138aa6c70f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120677,0x89c8293e36068cb0083f5cf2226b10c10087d088563be10c10081e4173c43d50d90085857f6e53a6dd9007f53dcffc5e8af80081f3d3aa7d889d1007b1b7cb3018486c007d656b2bac700e2006f29dd46cc52a7b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 935345218065343491491060434124188654902836254986904069864269671

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
