import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,30⟩
def factors := Factors.ofNum 5314 9934 5998

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨550,65538,0xd5c14db6459ea67000000000000000000000000000000000000d723f85c6f90288000000000000000000000000000000000000d750b55e78d497600d9056c673a4a9bc00d3fc38bb82af8e000d95cee62a3d7ed100d5534d367affa5f00d9d108efa704f9000d5c1cf6c22d4c9a00db34b021442740600d7259b34052dfca00db907f15501d1ab00d75cd55fa4ee27800db9e13901ccd7c600cfd5924bece32d2000000000000000000000000000000000000d90e3f709b60b0f000000000000000000000000000000000000d95f0f34aa8e774000000000000000000000000000000000000d9942ee4d71327400d759dd01f632c8700d731dcc7e6dd67a00d7cd98c9f38492200d7984c716970df600d933752c896dc8b00d90e8e161818dc200d9979bff5a8708c00d9610b1cf80d0b200db069678860376400d9a2e2f442fd66f00d9f93b3fbed9ac800d1deaba7f56d8cd⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨812,65538,0xd97537584b81dce00d934c2dc8911ba200d9946882f61683d00d94ba72f9f61b7100d9a3ab9547f105000d94d9ee110e538900d99085ab669416300d9265acbfdf6a2000d9295db35eb630e00d71e01df0c826c800d332da5ab349a5100cde20859b435e40⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69742,0xd79148a47f826a700d7972fbfbb9681d00d79b10334dfe90800d5c33af713bcb5d00d5ecda9a098d36400d7024904decf48b00cf39d76803a8cab00d1e32b0d60d8d5300d34a1ea2fb9503600dd4daf85a84eb0d00d92319b149ad95b00dd30381f7294dc900d904da650a7630000dbff6518f9323fd00d79db459d6fcbce00db76c97a4f745d700d709cf607dd354500d98beb984fa432b00d3804ddf77e775d00d1f3e597fd3300100c91db6780dc89bb00d7923af2bb349ad00d798220df748b2300d79c028189b0c0e00d5c49f1ce2b4d4e00d5ee3ebfd88555500d702fb17c64b58400cf3fb9974e7884900d1e61c250640b1f00d34b972ece48f1c00dbc37a14c7b6d7800d923b30fc183aff00db9cfc38a4d816400d905687e210ebe700db5c4397e350e5200d79ea6a812aeed400db007e2ac79a4e400d70a8173654f63c00d910198535032fa00d381c66b4a9b64500d14094d321e6fa000c925789b19e59a0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨597,77561,0xd566c19214a758e00d56c859a12416020000000000000000000d35b329f4837b7f00d37b2b1f59369f20000000000000000000cbbb813ca6e4d5500cf20577c737f59e00db930a0badbb45a00d7527a4e599d6b600db485b845450b2500d70d6d0e96358a500d9e4b2fbe0c740d00d5707fdd946c8aa00d93374c9e34455c00d39037f845826fb00d711223188026da00cfb1c67002f056300cd89aa2aad0a52600c53b3b8abdac20b0000000000000000000d568903e4eb000900d56e571385314340000000000000000000d35d58fcbb93e8800d37d5fc385e8ce90000000000000000000cbc606d1e31679d00cf236cdd4fd278c00db12a549ff61e2b00d753f7a04845cce00d9c16e0aafdaf5600d70ea950c5661e400d94cd6c063d30e400d572533faae08b000d7a8784ad02144800d39275ab9a5736f00d57aefb2308fc4800cfb522cc595641a00cd11a712df5792b00c52bf8e3223c21d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨623,83045,0xd30f21e4f8c2104000000000000000000000000000000000000cfdfd70bd627ae9000000000000000000000000000000000000c9626702bef07a700d970e745ffeb4d300d52de86193cd65e00d9179c15c09528400d3bd31d6067842d00d77a67f22a9300200d3131a8ab727b2800d5afdd7a7e48bcf00d1043a6caa3f22d00d347d0edf2b2b7b00cb8e552389dfcfe00c9b6dace99ab89600c113715b6fd40f4000000000000000000000000000000000000d311411276c0aa3000000000000000000000000000000000000cfe41fe853dae1e000000000000000000000000000000000000c9681019e3404ff00d7f929f50c92bf300d530049111687c700d780c7352345cca00d3c06df0f7c08ce00d7055823a55439d00d3153debb3163fa00d52c21cb0d8fd4d00d10671fab87022600d1cb04297724cda00cb922b7c532395b00c934f72f7491ed400c10e978326b6b68⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨696,87310,0xd58489af1370f3800d1ca2a8dea2adb200d518500fd77b10f00d13e3230c09285300d362732bb9adedb00cf67f6007a5972c00d170aab6928b2a400cd25f184acd120400cdd8ec59fc4da3300c71507a8a18f35e00c521a802198607b00bb7fa29f8e07896⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨581,91256,0xcb7f9b2ec31f85b00cb8c58020a1216500cb94b59ff00e16f00c7bae23919fa84a00c90701dc6d5fd3400c91eb0d0a08b93b40bf5d269ee00009200c1de91809a5940e00c3450a6f089334500d37e42612452e1800cf2d56c8716e7d300d304c29d19fcaf700cd8b6dd936e15b200d131d4b2d0f502900cb9a68b1a592c1900cf1c9ed9c5cf46200c92db825e9435b500cb28240b84109aa00c379864528e216b00c1563cbae8abc4600b7e6bea8d7e6ef300cb82e1581c7e7a900cb8f9e2b63710b300cb97fbc9496d0bd00c7c0a80bc43aa3e00c909e4c5c27fe2e00c92193b9f5aba3540bf7931316158ac400c1e7d6171c0df3500c349acba496d8d800d3741a5b097958d00cf2f691f01cddfa00d1ff060020c0a7300cd8e3ca68f3cae400d12d69d55419c1c00cb9daedafef1b6700cf1be41b75a182000c9309b0f3e636af00cb311c12995d0bf00c37e289069bc6fe00c15b41b24eee25900b7f3b32b2539495⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,94437,0xc7a465d3f2633c800c7b220bcd2952fd0000000000000000000c3ecf3b7cd3cb1600c523f4d4f3803a40000000000000000000bd03ecb7a95b07b00bf2bb09768e2c6e00cfc637647e1023800cb610a92c43773a00cf2b2dcfe18a16b00c9be64b9d0ef77400cd51efdd6409d1b00c7bbb20840ad88600cb3476dd34b9d2300c542570365e6c2a00c75f53a5d7a480400bfb98dddac79bfd00bd9a868b592e11800b51e979c76c89ef0000000000000000000c7abdf3426ddc5a00c7b9ad7eed8c16e0000000000000000000c3f945b5ea4c63700c52a591129a3aca0000000000000000000bd1db7e3479719900bf375aca15fb40e00cfbb3947f82ef1b00cb6631309de29f900cf25f056e62631100c9c53a2aa6bda2900cd4dbf46ffc6f9600c7c34bfede10d0a00cb3393df4107ab100c548e0d6df7778100c764edca4d4f7ed00bfc617b0dfafe7500bd9fd34147ed97d00b52af28ded8e884⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨666,96044,0xc3d29d5cff649d2000000000000000000000000000000000000c12ae374fe98ef5000000000000000000000000000000000000b99c3de45aabfc700cbfad154d09e17200c78725db3499c1800cb48b7e23592dcc00c5e739bc672d36800c96eb86a37d6a7500c3deb13493e2b5800c74e83814c1bc9e00c15814822dfa6ab00c387cf2a51dda0b00bba61e972b9e1e200b9c9e13d21d422300b11308b862efcf9000000000000000000000000000000000000c3e8ff5d024761a000000000000000000000000000000000000c13e2f631b0036b000000000000000000000000000000000000b9eaa430a05ae3d00cfb1fff15904e0300c796c2418f8e79800cf197d36bd505ac00c5fb94d9276c36e00cd3a07fb3500d8200c3f5390cc866b3800cb1e73ac60646bd00c16bdb32355aa7a00c74f83ee854a80e00bbce5c46197280700bd8817d8914fdfb00b149a230bb8655a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1570,96754,0xcbd7f91d62e399400c3c580a1ef3fb9f00cb2fcf8b2ba3a6200c31976bc62f11cd00c94f82f82f0b00c00c113b02c7def06300c72c085da3d9bba00bd81224ac54ab6900c34bf90fa53fe0c00b793fd728de076200b974523de72488200ad3e438ff77323c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨921,117288,0xbf069657aef81c100bf113d175579cde00bf183bf1109a73f00b9e34d53612282800bb1f7bc82b5290200bb3999273037f9e40b17a3ded0d4250d00b3ca37174aeb32d00b5363afc3f6473400c92c64f28c3937200c36689015ab493c00c73ed3c313838d400c16ba8be71a0da700c51e9969120dc2a00bf1d00093f1829100c19dcbfad5b033700bb4a2b732c681a800bd652bb0373e16200b567e0d4d4970ea00b385e5ff785376a00a98022a6cdcf5e2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,114586,0xbb0c14aa851cb7400bb163766e0452720000000000000000000b7091bde202e6c500b73b0e4c9866cf20000000000000000000adf2a7d11512f0000b1164dd4ab43eb900c51eb222b948df200bf523bb22fd610e00c3375ab8262d08f00bd5f9f53b9ca78c00c12089c4a00028800bb1d4cd8041e8d900bdb613826e28dbb00b75c6e1cbf5b89a00b9aaac9b03499f800b19d059733441f800af977d45c14917a00a5a1b248cbca9f7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,112910,0xb72072e52bb67dd000000000000000000000000000000000000b33cf9a5e06bc1a000000000000000000000000000000000000ab74118dc9b29c300c11d2c055f46a7200bb502b6a84955d300bf3ad4e1d5f74bd00b964165ffcddbcc00bd2a8c5f6c02ac700b728b2df531bf2300b9d25babd6b42d500b36e524f5ba84f100b5d6f2c832cbd5b00ad7ee214f49178700abb787a8a6e40b100a1815ed1d4faedb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,112110,0xbd279a024a62f9700b75ac8d7ba618e400bb487115cbb9d2a00b571aa1a1a27e2500b938b175473b8af00b3341952d61985d00b5e2b2df7949ad100af68558b023cb9600b1cab7d059c3a7c00a914d37b3b3ef6900a79c8d6d1dbb2d1009d1fbc8084de93a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,112800,0xaf1ea2a44add8e800af2989a8631901300af30b2b79ce4be200ab0827637bda63600ab3b1b7b4d2259400ab5823d3f14cbd440a14eac8c8f9848700a3d428aed079f9500a53fc5df42f5d5700b93757cb0ab69bb00b3692a22147a3a800b75686c7c09fb3b00b17bff98ef7b23300b53f6c826bfb79c00af35939181760d300b1d8325f33f77fb00ab6a9020d9b78c200ad8fc5f30e431ac00a57437d2cee84b000a36ae6df45daf99009973b1b3c3d1558⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,113717,0xab28a6392e8651e00ab336fd722d7db80000000000000000000a71e3d40cfde95600a755680b025792100000000000000000009deda5a4043871100a11ee6351560eb300b5424c6699534ea00af71aa5a64111e300b3602f18454b9ff00ad82adba30deff200b147f491973d84a00ab3af80dc000c6200adeecc96a88c28000a77a47e8103d0df00a9d391d6b55e3de00a1abb6163d30266009fae1969355ac0f0095ad13105296a1d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨301,113882,0xa73ee3348fca29a000000000000000000000000000000000000a354295598c907a0000000000000000000000000000000000009b7bc918131b50500b14e3189c7cc30e00ab7c88f62f2157700af6d5bea9f5205600a98eedb3dbe538d00ad564cde582971200a747d8b2f4dfecc00ab063ff2ac1ab9e00a38a54a04b40f2200a700f84fea2e581009d8d9db8f221176009bdc812150bfa000091916e43e1c62a5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,113973,0xad5f0f2d1b4373000a78cbe64169422700ab7f5f40bd233ca00a59f6b37dbb448c00a9660e7485af6b300a3532e4a3f4329c00a70e1b8f4f6f028009f820d953774ff500a1f3dd5060c39c100991e918fae5f1580097c2d24572d4da0008d2cb36bd02b096⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,115015,0x9f3a5edfc92bb52009f465f74b182119009f4e4170890f7e2009b1ae8dcb7b38ed009b517ffab7f965e009b709acf7c05fbf409167d98efda9b840093eb5796fd2116200954e6162bb3b9db00a97215710a73d8700a39d5fb6f93d93600a78f269e791a8dd00a1aa3295cde151500a56c7566cbe4c84009f53a04745e450a00a30748f82071ccf009b8457bcd1efc31009db2de358caa26c009584abd81f02ff800939005f5ca135c200898e3d098bbd673⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,115995,0x9b44cd86b3f124a009b50a6bfebe807f00000000000000000009733022329d700a00976e1aed3cb20f700000000000000000008f0caf15f2928820091306d1d450bc5300a57db1d08b0d200009fa5dfd4cfbc9c000a398d8ab5967d13009db0761bdfe166f00a174f684dc976ef009b58ecb8e23bfa6009f137d4a5ee5b530097959b4839f13df0099fdefcbeb7e0e90091c2d37b997ea10008fdeec7d3a74b380085d076b5e6a4665⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,116083,0x975d291afedabcf000000000000000000000000000000000000936e19e873550d40000000000000000000000000000000000008b9f7460fbe023500a18a27314b1e484009bb101daafc741f009fa6c2cf3c22a830099bd4fdb4fba7b0009d848a7073e1b4e009766fc0b0d1080c009b242296784793d0093a825f16f92c0100971995b831c16c4008da8f43e1845a89008d0abfa09f82ee80081b795a9a03a67d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116046,0x9d9cc7a01f4b8fd0097c2aa69131a898009bbacfea901bd380095cf93cbdff1a1a0099966cc85ee2d090093741d62d7a129700972db52836830c2008fa1cf719d250240093141dbfb65a8ba00893a4dd2799d6cf0087e9c1cf8381ebb007d428a6a07c87c5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116687,0x8f5ecb82fce1c05008f6b66b421c1ee9008f73d05e8bad925008b4185b1258e7b1008b7a81b41166c45008b9ab89b92790eb0081bd9139e7fc1300085247b2b8f40b3200857f35c52713af90099aee0aaed845f60093d559417bd16c00097ca3ecc80375e00091dd3fc53b5b7a200959da5207ada129008f7962981c7fdc00093285ce0cae2904008baef762d7c18e3008dedaf4d46220e40085b8c12268c7a2a0083af45bd2b0f7500079c3436fcdcb6e7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117009,0x8b64bf78541c655008b7179619cee8e100000000000000000008752a8fc0a6c9e70087920307e51755900000000000000000007dd34bf8a7c49330081464b498f56c640095afbed96fbf2fb008fd4fd08aa8bad80093ca1223fe02458008ddc57ee496082f00919ee6767db76f5008b7a3cf3ee1d8ef008f30d09754900920087bba6280834076008b197e8ad4892d30081e4b433df90194007f419502f06e539006fad91dfd2a3704⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116711,0x876f565fe570b8a00000000000000000000000000000000000083778f4e7c853c800000000000000000000000000000000000079e526fcc7a3fe00091aa0ab5b7de322008bceb6dfb28aaef008fc59c60434a71a0089d84d6b565f1f9008d9dd01916d3ce2008779bcb1a3da556008b33b91303687ff0083b5ff60bf81d7b00871f97d6d478dc2007d81e2e398119af00756be86c0d3174b00676c6b30c166e28⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116652,0x8da609c917dab560087ca72c14c98aae008bc0cae058e046a0085d2bf99648e9db00899646188294b0100836f7b3aa0d7a130087250b2be90467e007f842728b9fe09f0081e8d9dca9a774600771ac29d5396928006b7f02e6197e93900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118060,0x7f276e2e0ed6444007f386bcce009305007f420a91c84a80600799977130ea1762007b0edb691c685c7007b2f6951edf6310006d5d63ec535f36b0071ab407b5f412a800732472be729b6f400899ac1716f539070083bbe455945cef90087ace40628acb3e0081b92c539aa3c84008574c5299670cea007f4898a6817c0490081ecc8154bda937007b43fa48547333f007d36e4de2db4d5e0073530c253f5327c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120296,0x7b0361219d2573b007b118a0bdb9f5a400000000000000000007555138f1653b650075d02073a066fed000000000000000000069072cf47755990006db8919c71c757a00857af5cb088aa2e007f96351251d58f30083838910f9cb5aa007d8a4f91a8a7491008147fc73be7e60c007b1aeafe977e438007daa2b9f28fe58c00770df40929c2a2f007926c6308f5dd88006f5d9d793f87aa90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121983,0x75cb8adafe0d454000000000000000000000000000000000000714c844bf0ff86f000000000000000000000000000000000000650f60e2e6a11f400814f4959058ca61007b6534b5fa672c2007f5207c82f4f8c10079557ffdc064cde007d19a7f46465cff0075e005517ccfaec00796b3c8891554800071b7ab3f76c3bb000750abdb9c11e2ff006b07584ded9043e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123227,0x7d205d7340bbf85007731d83787d64d4007b1f70182cc1f0a0075209cf8b203fc00077d6ebe014b82d900718b12f99189c47007526721139388cb006d3ecd7dff3ea80006f98fb684296a290061446d3d9dc3d8c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6915996048486532297270852337312435934096669683039843127881308

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
