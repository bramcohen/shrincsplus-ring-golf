import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,27⟩
def factors := Factors.ofNum 4282 5249 4457

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨57,65538,0xd5cf43b92574b3d00d5d0021c99e0cd70000000000000000000d72b991625c38b100d72e2d222aba4430000000000000000000d74c374bca01da500d760072146c81d500d90de125f2ac35200d50644526fd7d2e00d96838382e826f400d55e331f3ffe39b00d9e04140eb7e55200d5d083d27716f0900db3f3b04e03d44f00d72fcff9c05818500dba03d254b55b2d00d76c272272e1ad800dbba0cfd965a7f100d1c6d3076c0802d0000000000000000000d7248b4cf20fc4000d725054a9bc0a7b0000000000000000000d77a1bf63e2663400d77d69cee542cff0000000000000000000d7a1d4dcf72fb5000d7bb38637c6587400d57952b22ac4dcd00d54b702fa18170e00d5f795ccb6f88ff00d5ba74f88edb8d000d74f8d60d0f96a200d72558672b2640000d7bd7d5ad4903b600d77f828d4a6e61800d92080020f3b8c700d7cac226fcf909900d91e8309f605e5e00d1f11ed3174cbe8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨73,65538,0xd72f54ecd4851da000000000000000000000000000000000000d70ec341b38dccc000000000000000000000000000000000000d504b7fa676585600db2dcb1db6a8b7200d715659b7c5908b00db47e509df0820600d72b6ca5e79962200db56582074b968500d73047efb02b25500db4b42eddd9749300d713092f6d57c2d00db0324f00ae59a800d52f3548700015800d70bf7611de2c5700cf31214a554e47c000000000000000000000000000000000000d77f0d469ee247f000000000000000000000000000000000000d75580c9765489f000000000000000000000000000000000000d5457d647548a2500d7ab06d409e1ba200d75e9235015b7c100d7d09728302bd3f00d77a528a3505ab900d7e5d322bd72bf900d78044b1787cbc200d7d73ce9d58132a00d75afaa66b3ae9e00d77004d497f643400d57bf098452f34c00d369e341245f02500cf7413c42a18f43⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨188,69044,0xd7c00babf96bc5600d75d210fbbc25e000d79fc59bdbc0ff100d73e24b3c259fd400d76747b9eaf9b4c00d704348faceb35d00d714de667467b7f00d563c3fdb2b78dd00d5440a52bb4672600d317ad7658c1f0a00cfbedf9b1b9befc00cb29105ddebd4b4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨334,76246,0xd3ea1699c5b447d00d3f34bc1b1f175b00d3f957de85bc01400d1eb330dd31d7cf00d30ec0e1ef700f000d31d15f0837cc7e00cb9392c3c8b12e900cf04682b257d4f800cf5afbab841bcdd00db056d758018a3300d5b9b023d9e9e1800d9b28dd2291afbd00d567730137f4ccc00d949cdcd7e917ba00d3fd769685c485000d7b3966f1db88b500d3262e3104b610c00d5a2230269320ac00cf8ff7ead5e249000cf4a434d43e2b3800c5bd497e505b84700d3e7278e3423d8b00d3f05cb6206106a00d3f668d2f42b92300d1e761646b7d2ac00d30cd80d3b9fe5e00d31b2d1bcfac9ec00cb85313c9d189bb00cf00cfc95a972ac00cf576349b935a9100d778123067943c500d5b758d11af0b7200d739c8a33d0335a00d565833e1eecd8100d5ddc77243741f100d3fa878af43415e00d53d0d25638c5e200d324455c50e5e7b00d331b20bf6df8f100cf8c5f890afc24500cbc4007cb290ae400c5a79c9a4465386⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨473,81367,0xd19a4768ac5a6cb00d1a1b3ae0b4bd170000000000000000000cf7d6fbb429795400cfa1e7ddcadffd30000000000000000000c9425c2009a4f4500cb562999db945dd00d904369e733726100d3ad202aa878ab200d79471585f9278a00d34583309c7fd1f00d71c54ac51c1ac700d1a6d60f50cef2d00d5599d5214c424200cfb9f83c6cf0f9400d32bdebedd65a5a00cbe8eef4b550cc700cb3b643c4dd3ee500c3104bcb7394d550000000000000000000d194af816fce14000d19c1317b8907320000000000000000000cf764d888d9b3db00cf9a9e7a7ed25ef0000000000000000000c928dd38dd19f9300cb484ea7fc6c2a400d5780231d7ebda600d3a8498f140244500d5257d0e54cb69600d341a60a10ee52d00d39deb34e2cde2300d1a12f8e6b1eb4400d1f99999aeeb4d200cfb295face7961300cfb8b57d6ce77bf00cbda6682c532e9e00c7c04cce31d26e700c1c8b3d163cd0d4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,84935,0xcf3653647b17978000000000000000000000000000000000000cd13e8b84fdafd3000000000000000000000000000000000000c713f9da492233900d5b9a2f426f412700d166458d2df74dc00d5481b494f5ea3e00d10301e2df5a68e00d3b4638bc4e6ec700cf3b083489c874700d1ee2ded811c1dc00cd2ab3fbc9cd84300cf7f5cf84c15c5300c7fe8eea3cf9c9400c780582dae500d300bf13eb4df0376c0000000000000000000000000000000000000cf2eab671f116c3000000000000000000000000000000000000cd0a6e8fa421324000000000000000000000000000000000000c5eabe0c7f73a9800d3400686b287d8400d15f6853154546e00d1ddcfd1ef39fd300cffb376b691e69700d13ed43fab48bc000cf335336049970d00cf6b1e4e805701e00cd20fd4dde7712400cd1b8202c3e01e800c7dc4d09b93e16b00c512e05ab8445bb00bdc084b513c52a6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨450,87982,0xcfe6093b12bdb4800cf03b056f97d3d400cf5d7d49846798200cd66bfc30b9bbd800cdbb2a9ee40d98700cb9635e18cd37ae00cbd515e7583726600c9532f9e8ac627900c941cb2d91af32500c387db997601a8300c134c0bca8dc33300b968a965fc91e57⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨308,91080,0xc7c971da5d3f81000c7d7d1a51a9984e00c7e1426d528243600c51d848369343f400c54d7b0b3d66aee00c568cf2ee0d013074bd30a950260d0e200bf6d9865f3a133400bfe6e5cd6aaccd800cfba536c7e0285000cb5cd5ee05306e400cf2f19aa2b16fae00c9ccb51ea58c2f200cd67e998061488700c7e7b0f6e985ee100cb5945979ddf2fa00c57a26aea41c4e700c78ce3d0e7c5f4600c118915f41f2ef800bf44c556b8e356700b7053c511f6482300c7ca928ec7928ed00c7d8f25984ec92a00c7e26321bcd551400c51e891616b5c7600c54e7f9deae837100c569d3c18e519b274bd367b4977234f300bf6f7fd8741faa400bfe8cd3feb2b44800cf1ebefa135b76d00cb5d8ec1e4d7bf600cd8b75052d5d73b00c9cdacf9246f64500cbd811d36eebd1500c7e8d1ab53d8fbf00c9c9b257f2f52a200c57b2b41519dd6900c70db6949acf64400c119851882322b000bdb44874307684e00b707df3b93874c6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨373,93483,0xc50de7fcba4700a00c515efeb45083d00000000000000000000c15e9fa1a08548900c1958232230c3300000000000000000000bb08dcecbc529c700bbf377ecf28696000cd1245f8201399500c7ac03c4352932f00cb6e5b30c47f68b00c713386b30c147d00c9a85745f4941da00c51b876cccd05f500c79542a40db3cf700c1ba182bc386ee800c3fd245a1af540900bd609fe1a868f4d00bbd0f47f359634f00b36623e4e7e4cb90000000000000000000c51469a06eaea4100c51c74e589a5a230000000000000000000c169f4c6f36d11000c1a0ec3b5df9b0c0000000000000000000bb19ca30becc63300bd05836524a203100cf38e06134575b800c7b4fa20d3e8bb800cda1eb7679a777400c7190c9e400824f00cbe410ce852896700c5220ead46bebbf00c9ce4cad34c186600c1c58f76956411600c72266aff4c84aa00bd6c954203b228600bf0932b45e8c80900b3645700ba7ff02⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94439,0xc14525da688a41d000000000000000000000000000000000000bdcd187591f69ca000000000000000000000000000000000000b7bac1a9291b09200c94600f3fa0444a00c3fa96454034d5b00c7afda5b4ea086500c34366466f632cc00c5f240732c9ee8100c14c97280ca0a5a00c3df0fab05bc15700bf032b347f28bf600c134bc71e119e6200b97ab15541069e900b915a9678e3d5ad00af6e03412f1651e000000000000000000000000000000000000c155653206588d9000000000000000000000000000000000000bdec22fd3bcdbc8000000000000000000000000000000000000b7ff36bd449d9d800cb73e34650ccae900c507db57f586cb800c9eca28ef8898e500c3518389ff91b3300c91c308ab13f52c00c15cf21110ab57600c7113e6bc7f15b100bf1301c3b93085000c3603097c85093500b9a241fb8e8cea900bb3cbde7697a6d700afdc40100949719⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨915,94716,0xc7b4f48ca8d001100c13d475c059935100c7208c8e9a6ac7b00bf95b799e53e54a00c54b57e20ec534a00bda2b3decefd67300c33a608172305e200bb41b718abc957700bf83e630ecc8b9900b5b25c781bbee4400b74c320ff55ffe700abee27e0cb00a16⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨525,100258,0xbb08c2ebab2e95200bb1139aa9bd3e0f00bb16c8b920235fb00b742f38569846f200b774ab536341ab700b790ff748487c3874afb3bcfe5d41dac00b1ba4f0c89e281400b3236fe5e717b5100c364b57510ef4b200bde5b0ba6c50ff000c1bcdf7c06a68b300bd23cd1a5bbd9f300bfe217709b8a29c00bb1a923dfd883d500bdaee97d20a22d000b7a2f9657c0520500b9f3cb039388eda00b34e7361637db7f00b1f410f88a4853800a966ee91561d076⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,101158,0xb74560331c7299900b74eba2be4b7c8b0000000000000000000b3a4e4dfe4f63e800b3dff369b65f23b0000000000000000000ad4c4f6e189297e00af2f81529e1485000bfb6720a894231400bb25a29e3b3276000bf0f84f8d8636a400b95f04dd072522400bd265b749a3ea7c00b7553d74a8be73a00bb0c95269cc238800b5039fc68e2f45700b750d9372e6e07f00afa87e3b5c303e600af406931da1921b00a5b226fda9bb711⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101221,0xb39c30c9c88fc20000000000000000000000000000000000000b11f13ed2dd7f79000000000000000000000000000000000000ab132b32b828a2300bd0de0a104b54fc00b766adafab2aab000bb4ea1810af216700b5ade7c38bd9b3000b96cbb7cecdb95200b3a508191afabb900b74fb5d583fbfda00b13efbdcfaa81ad00b3a6e1c86cd46bf00abcd759549c6f1500ab7d5d902bb356400a1da3df3228fb02⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨446,101461,0xb9514edd3eb8da300b3bbee55c55628800b7a0d49654f205700b308f75beecee3f00b5c30cc3e1efbb100b100937ca48620c00b39676c941b084d00ad7201105bdcb2500afe1e437c1e84f800a7be1e55568510800a7a771b01ec796d009dcc27d88d290fa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102660,0xad1c1a2981aec3300ad252e711a201d100ad2b24f6538858d00a94d0ee3553dfee00a9816108fc080b500a99f30d65da5c8d74a194f0f66bd04c100a3adb38ba8f4f9000a51be6765e1628000b5a685d6b52f36d00b111bfacad071ec00b5013d652ff175300af412730768c9f400b30ff5f20841f1d00ad2f34f86850d6c00afd82ef7ffe6cb300a9b21bb4969f13800ad0557afabc2b9600a54628be579a0dc00a3eb67c4bebdedc009b4d7fc04a35b3c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103647,0xa9597340004b50200a9637bd0f85ab6e0000000000000000000a5ad8317542140700a5eb1d8f78bf7a700000000000000000009f4cb3dd00742ee00a12a9241f8fe9ea00b301259ebc11cd000ad497ab05a4896400b136a65089fc14d00ab7fea8cb5a774400af47bb2756c8a7d00a96a78b058e206200ad21bb8c3be63e500a70a0fe7d63b47500a95d14a30b6eff500a1a0fac805a33c200a1495ea53a8bba90097aac0dd6249be4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,103789,0xa5b194b391cb850000000000000000000000000000000000000a3242c83d48a3130000000000000000000000000000000000009d1607719d17df100af3980b81dc184600a98ecd18841417a00ad7ae7d4fa4999600a7d1a0c31c5dcb000ab91d2263cdd77000a5bb02553596e1e00a9671a0720cd06200a3453698cc3493300a5b67e9a872922c009dca918cd375daf009d8c0545b79c1000093db2a93dd0dbd0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103970,0xab83d46d167915b00a5e8f6807b75bd500a9d39e558ae916900a51ca83b49f785400a7ed5347b05318000a30c8d74d2ae99400a5b167693718370009f79820f24745cf00a1f67feb1b056720099c52ebd08e895b0099bc99cce10edca008fb2025ccf36d05⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104690,0x9f2c1d71cf708f3009f35367c5bc638e009f3b48c55241d65009b61c759a2e3972009b95443106d6a20009bb25f97f0e66a30093a217e97e6db650095d626faa66115b00972c7c4012605ac00a7dad09506198fb00a32a7aceb95965300a71b892e9dd918a00a15769ee5d9bacf00a52673c30e97e9c009f3f4e11270246200a1f756c2648f1c9009bc4aa6ff964ced009f1592ed9be6f40009755f889ae38afc0095da8115590d6c2008d3f288cdf9fd50⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104978,0x9b6f4e6111c6f4c009b798a5b49ffe1d000000000000000000097ce56b21d6a6bd00990633ce6410be90000000000000000000915bb5b2ebf958a00934bc8676ba814f00a51b1b178910b34009f6385f8ecb3d6b00a351edc1d85e158009d997d0065b010e00a161485d8052991009b808f82f1f8c9b009f367df43120f3100991a876e3b5c291009b777ba6a8210300093c25ef49d7295a009345147590e25980089a2ca591f8a99f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104419,0x97c009d072e118e000000000000000000000000000000000000952cc4b052e391e0000000000000000000000000000000000008de3a49c49ad84100a14b69f1df58829009ba0748604f02cc009f8db0aeb117b730099e2e8e4924ff3a009da369eb96b5cce0097c997ac91d2cee009b7505529e06a3900954e7b7192ab75a0097c4315937647cc008fc8d8b0f83dd48008f12ba7c56e2fa800817a773c39ebbd0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104280,0x9d7b257f0792e350097dc26fa7df8251009bc68e3fe8768ee0097137862e77629b0099db9e3f105f347009500df548680a3900979b4ace682e08100915d4dcb2fa24520093c2c345c90d372008b2b9920b290ab500870d49a3ab1d55a0079e1e78868913bb⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105534,0x8fe5b30fb0b2cdc008ffd73e64458d720091057371e4a1e87008bcc6f472a3a0aa008d21b9406418a56008d3f050b6ada072008183010ba6e3ce70085c8e567590b99b008737f6cdd8e07ed0099a91ce4b3ce6a60095099721df5c9f80097f47b5a43464d900932c3db657b475e0095f837e7a6b754800910a086fd02d276009394d29232ee9f0008d51870d7471e89008f72a73c3805d3400876956955bc0daf007dc0e1bf2fb8d6000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107477,0x8bef507fac46680008d0280ead0c9e4c000000000000000000087d7bee750cc89700892715a9b3a9e3600000000000000000007d238204a53c1de0081d72311f6494990095c2f9a5a6df88f00911796393d36722009504406e0878b1d008f3538d9669b8d40093002040c5024b0008d09b4a77356b7d008f968364711070100894b9c67c132cc9008b8fc181e25afe0008374f2261a96cff0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108744,0x87fc0cec60e7e5e0000000000000000000000000000000000008506268890376c3000000000000000000000000000000000000792c9804bd0f61b0091cc082f8258a4e008d1bc86661a6e85009106705686f88f4008b362957326ec3d008dfe9924d523aa6008906bd4794d6ae8008b9257a5e570e1b00853d809172791cd00878e3da7ee28917007f199de1fa851640000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109726,0x8dc9bd4a4217236008919489e4f98b1a008d024dfc780d22900872f810725872d80089ed2a48ef62e730083f38aff4c0c85e008774a0b4a13fa8200810c3d0e9eb539000834474318638f2c0075675a5f1affd8e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3557429500385654925938008031554898479077155292915772579438921450

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
