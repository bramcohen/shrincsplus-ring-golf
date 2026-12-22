import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,32⟩
def factors := Factors.ofNum 5177 9468 5833

private def p32 : Recipe := ⟨0,65537,0xd173b259fe21d9700d1295b7b31b4adf00d373b259fe21d9700d3295b7b31b4adf00d573b259fe21d9700d5295b7b31b4adf00d773b259fe21d9700d7295b7b31b4adf00d973b259fe21d9700d9295b7b31b4adf00db73b259fe21d9700d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨468,65538,0xd7ad662d4a2295b00d7aeb6e401c04bf00d7af9408dbdd0bf00d7e2387a4c165f700d7ecbb8fa11297800d7f2b8e7538243c00d724d0e0c0c8cde00d7799d51ddac0e100d7a7a399e2bcadb00db19d25c79302bc00d70ff0b5ee0c16a00db6a7579f20a9e600d75c77daa9688dd00dbc78174951113600d7b02ab2d0d4d8a00dd127936d381b7600d7f685e86761a3100dd29634bfa8d6a500d7c3ce7491a73f900db9fafdd7cac60100cfa97957f8a313900d7ae5f01b955e9900d7afafb870f39fd00d7b08cdd4b105fc00d7e36dc6003635b00d7edf0db55326db00d7f3ee3307a21a100d72633fca073d8800d77b006dbd5718a00d7a906b5c267b8300d963ef99e97b53400d71080dc17039a500d9ca262e4f61bee00d75d37ab9b4a51f00db202857440530700d7b1238740082c900db5b8a13eef4b3700d7f7bb341b8179600db7670860f11d4000d7c5319071524a100d9e40807e6bf65700cfbec65333df90c⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨617,65538,0xd7a132422bb29a400d7a3cde15a8d6c20000000000000000000d73fe928a3eda4700d74b542da97deb30000000000000000000d3248b1756b41c400d3ce6d3542b517f00dbe8de6c405dd0300d7ba90071953fbb00dbf649047e6b70b00d7c20fc2aa7541c00dbe85fc406da34b00d7a59622e5fca0500dbadd72241535c300d752abad8aa378d00db20eff8cead11b00d524c4f50fee3e800d3d793bee74420400cb89019216f0a8b0000000000000000000d7a34d0d05f747100d7a5ea1c79298460000000000000000000d741b59743f1ba800d74d26cf417eb920000000000000000000d327c99edbf98f800d3d2191df38bc9e00db38ed36ee43a6400d7bc8fc24ded7e500db422fb0258651200d7c42f9c7d49a6600db39f7b58b741ab00d7a7b358ea6fc5600db153a9221661ca00d754823e2b3332e00d974854cd9abda600d526bc61e1d8d6b00d3210c1e38499f500cb4390ed405bd97⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨328,72006,0xd5d20ed701c96ab000000000000000000000000000000000000d5106e939d1d825000000000000000000000000000000000000cf94e7b1894905f00db9f076317e482000d766492221df42b00db6dda4b054efb100d735dc68aa9a69a00db27b07cc8c0a1400d5d5dcc5742ca4900d99e2028390485f00d51cab0e1f9d2cd00d7985db19474bac00d145dd1c1acabec00cfcbda54121ef3400c70e4a3e03ee5d0000000000000000000000000000000000000d5d5388d4773af1000000000000000000000000000000000000d511d42c6d8c638000000000000000000000000000000000000cf8d21db64cbdff00db0c2d914b2132300d768cac02c43ae400d9da87fdb80c15700d738092e86175d000d980d557882342700d5d90b03698883200d90edc3048af77400d51e1e96da626df00d70be4ba219581b00d142862d885f58400cf208fdcc7fab1b00c5f0daa950e2067⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨459,79500,0xd9285493d6db37700d57dbd83619ccd000d7d80e01d18099200d52693bdee89b2500d750dcd7a4969b300d37f9255a10762c00d59614a5fdd404a00d17b9430aa5ff6e00d342afca1ac2dc100cd179bd5a66b8e300c9d5c98a2cc919d00c1879c56c342e34⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨543,85421,0xcfe355c946eea5300cff0e87f240fcab00cff9d296491fcae00cd4eb403cc662b900cd8460c4322e97900cda2f60f255a93f3ac5186d76b8a043b00c7c3946aa93ccb700c9385840c350bf200d780db06406beed00d3377ee8c4c39ad00d719ee6ced0481b00d1b9ca869ddafac00d56a542ab91048a00cfffe55c26a937200d37c3b1efdc2b0600cdb65e3f637982a00cfe93620665b03900c96d5129252b7f100c7217f27e87b11700bdaf6a5165b4f0800cfe41d1286ead7600cff1afc8640bfce00cffa99df891bfd000cd4f7f6a4da360b00cd852c2ab36bccb00cda3c175a697c903ac51e201334a071100c7c562a04beeffc00c9393f5b94a9d9400d5f74861ad9b62c00d337e7b30fe614d00d572cb709fe85b100d1ba64bf04860fc00d3dee3965f9c10e00d1005652b352b4c00d1fb4d4ec56780b00cdb729a5e4b6b7d00cf4d0b541f01f3d00c96e3843f68499200c582662adcc094d00bdb1f9a79101b11⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,89725,0xcd29d414281539800cd32018711fa2120000000000000000000c99827756c0468a00c9d6cae6b280b7b0000000000000000000c197c76089cd04900c50dd83b44acc6c00d50c35e64beb71400cfa9be35264d3f400d375af934872e0500cf1e5c34cb43c5800d1c68ec74e664fc00cd37b0e05e78ee500cfc92e1704c986b00cb0040ff9d3f4b300cd2d5435541f2d900c59a10dee55defb00c34baad07df91a100b9e003e1e6b616b0000000000000000000cd2ac6f6c301b0c00cd32f6b78f7a5270000000000000000000c999c350477805500c9d8771012648b70000000000000000000c19d7a72cbef63f00c50f37d0806a58800d35ff628dabd18500cfaaecc8ddcd9fc00d1ed53c69d57a8f00cf1f2f0a150d1be00d12d5ede1eb1e4f00cd38a7a2be77c8500cf31727b5306b9200cb011c40cd10ca900cb97a441f24159400c59b9c04d9d328c00c1c0152cf1adb0300b9dffef874b44c5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨678,92142,0xc9674caadb8ab4e000000000000000000000000000000000000c5ff1a3142276d7000000000000000000000000000000000000bf4156970d4ed9e00d15298c8ec52ff000cd09d5f4879dda300cfcb855c85f3f0900cb5c137d3e9f1c700cf0fcd68b18abc100c96f3d7dc482b1400cd0a2e16d575e5300c7206b37e7064d400c952c081549cd2200c17152ff425f57000bf6aa62525153ba00b5aeb30795de764000000000000000000000000000000000000c968f6e6e61e37d000000000000000000000000000000000000c700e0e5b8cfc7b000000000000000000000000000000000000bf44eb8955c569400cfbd2a0acfbc2eb00cd0af91e18ae08900cf2fe893e7c297400cb5d99e269a8e6000cd6900fad0a9c4b00c970ec77c0887c900cb6415806742fd600c721cf597310ab100c7ca5b3c5db026800c173535b2abca8700bdec7256382e39300b5aef009012339d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨738,93749,0xcd0a3ee348bc98400c93d26197f4a0b400cb64acb17ef231a00c7966c29fb16fc300c99c30e2ff782e400c59d41d3e15b00300c78402e478ae7d100c327f66774ad55700c3c000e75d082ef00bbece59f6ea65d500b9c81506da4fa1500b11a30c1546a1af⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨539,95716,0xc18ea5402f4eda400c19d44e0925006e00c1a6df95842daf600bda8f4fc9de217900bdfca8aae5918e200bf162cef1228cc03ab5275ae2a39e26900b7a085fc772971700b91c8d33551a7c100c9ce8b6f3292e7200c565740836e06f200c92c0b9e1b9df1900c3bc4646d071a9e00c74b0f756573e9900c1ad6aaf3da723400c51ff7a840603cb00bf254eb1b625e5c00c1152cc3bcaf87700b94b3dd999a889800b713227987239ff00ad75d9a873a2ed300c194b8b03d7418f00c1a35850a07545900c1acf3059252ee000bdb2f1f42d465f700bf0352d13a7aeb000bf1b2b6ad9daefe3ab5552b20e865b1e00b7af0418f80e3ff00b923cc41958ce3400cd184f77ef420ea00c569bdf4391f24300cb6baa74b9e906f00c3c1cd9b99bb0f000c99141d481dee5700c1b37e1f4bcc61f00c75d06e36546a4a00bf2a4d2d7dd809b00c34ff2299d899f800b9527ce7da1af0b00b94d7920dbd325c00ad8835cd6f140ed⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨776,97459,0xbd9cc5e75b64ff200bdab920779d17f00000000000000000000b9c4a8a0525362b00bb0f48151b75b230000000000000000000b1aa55bdb5cfe6b00b3ff4eac1adc0e200c5edf6caeaf454200c17ad75ee875b1c00c53abb30dbbcf6e00bfce21f1874910b00c3555c72f18b33600bdb5e58cb1e272200c129a39cea7f52f00bb2d5725b20655300bd3eb91b27991bd00b57cfd2ae6ce82100b33df80b0c6a34f00a9b395b3ee553990000000000000000000bdaa5a7f816d50500bdb94a97c9482760000000000000000000b9db178e3650a6c00bb1ae60b3104af3000000000000000003ab31d562b6c9f08000b51583804b71cd100c92b59e390caf9300c184986bb85d4a800c77d7731cfd49ff00bfdac9dd0b7bd1d00c59dbdf530d27f500bdc3b69e76d97cf00c368bfd6081822500bb393626323ff4900bf824dcaf1968ad00b5943706f7c0c8800b58163cb24241a000ab067fc67d2b955⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨907,98158,0xb9b6ab4e44ad986000000000000000000000000000000000000b709e245e5dc7be000000000000000000000000000000000000af4b4cedd51941200c3004d916c71d4500bd87f0f51049db300c144cacb4325d6100bbdbeb2d7f47d6500bf5fc3bee25fc1d00b9c30cedc5c8cc800bd35c35192e7eaf00b735abdfba752e000b9598810785152000b161ef32251394000af5d012010fdb9300a596002ca9bb9eb000000000000000000000000000000000000b9ce7351e8ab395000000000000000000000000000000000000b71e721e56c027c000000000000000000000000000000000000afb86b6ccd7834700c536a603ea3857200bd9892950ea02fb00c389a8eb2c7ab4000bbf1b70ff08b1e800c1aa59f833cf9fa00b9db1a013f979ee00bf7771a3b6d627c00b74b17633b9fb0500bba2cbf2365450300b18f3f38ba892d300b1a70185259805700a706f75651e26d7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1131,98354,0xc1400301b74d93300b9ad0165d6270ec00bf94a5d4cf24a3e00b9054d6d4d7e1d700bdb46f24250681c00b5f173b2182cc3e00bb7add6701adc1500b34d28ba3c76f3700b7918de7dc35a3800ad4ea180161908e00ad87500afc2217d00a1bc61b338fb03d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨680,117729,0xb3b1b1b045258b200b3c377060fd9fe100b3cf22e5991651300af86ccee84c38b600afd20f276725e0100affcf0c8d402b3b3aa70440eb04d2c5500a96245b61ed28b200a9e532b1b3c0d7600bf013d8256c68b000b92dc66e90ad79d00bd0f8161fdeea9f00b7300cb0b38b33400b9e3ca0d1ebaf6000b3d71683cdca5a600b7586359b82f9eb00b10c1365c93531400b322fe93cec629800ab1aa9aeea9fb0900a90cb4ecf66bc5d009f08ffa756850a1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,115515,0xafb4f49e2266ceb00afc5c39954d293f0000000000000000000aba5c91ffe1fb8600abf751cb106d9de0000000000000000000a35f751651804b700a5a721955431c8800b9e56d1d0c0609700b51a8420b92797100b905393675ef0f800b322d408305961b00b5dea07e59a895e00afd183617090f2200b365f32bc65773900ad16e875b92aae000af54986da26bd9e00a73ed14b941abd800a52042e313c5bee009b238c2927f0c3b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,113999,0xabcf9d60bf89519000000000000000000000000000000000000a7f09db3dfe1d39000000000000000000000000000000000000a106a9deabe8cdd00b5dd8e62102e1c600b11582a61782e2e00b504e2fb158487f00af22b2cd7e7993100b1e8814c4d0e47c00abdd2d0ed8907c300af776bddec229af00a9204e2da68420400ab71c9fdfd3367a00a31f76d789d154200a135ba782894e070097063d74bed363d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨367,113283,0xb1e84d463661a8c00ad1a46f9429202800b10c3cdc7247c6300ab294ae00fbb1be00adf7af4e543210c00a7e75e8b785b46800ab7dc383a77bb3100a51585eb15cb9c100a75feb9fb43b505009d84f6149f6c924009d1b16e7a40d3980091686b4b11f6a05⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,114083,0xa3bb86fd9adb1bf00a3ccc5fca0633d000a3d819a149d30df009f894a45f7582c9009fd7c6f1289569d00a1023fbc3abcaf23a95be3dee704ede60099443a6c0b8d3d20099bca248a6299a100adfa4659bae282700a9213ee989c440000ad130ef6d8989aa00a72c423071f27dd00a9f8dd7e8d2471200a3dfd12335476ff00a76ccc1fc49c61f00a1107025ea5375100a326be934c31117009b03295f319bac50097d80b2fa058f2c008dd3ed55ec037b6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,115148,0x9fc01dff4a1408a009fd0f3f12c6307300000000000000000009b9d85c3ff6a0c9009bf168d4ef8e2c400000000000000000009343c480f33a97b009587a317cc6e1fd00ab0125f8d00180b00a5225d8a3bdd86500a91523d6bab667000a32b2d58308eb5a00a5fae8aa0ce3701009fdcb637dc17f9e00a374f6bd08baece009d14c240d467223009f516f86f2e652e0097264dd19a597310095145d0be328934008b0b10a4517330a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,115442,0x9bd5f82b6b8a00f00000000000000000000000000000000000097e0c7a44a6f4010000000000000000000000000000000000008fec48c3c64cf1400a704bd276b9874400a1242c0ea7d3f6b00a518d15b9c3c952009f2d535e506402200a3020dd8479347b009be3b7a22faa043009f817f0e16f6c480099190595e661027009b6b9d64ed62f8e00930bf124d0eeab100912cc568c2e0b540085e871b61dde067⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,115600,0xa30b41dda5f6260009d2926c636f233100a11f6103884d486009b31f52b177a861009f0731fcec12b2e0097e7ded29262dc7009b8349583c2370500950bc6c1a3de599009759a94039aa3f9008d6f50a46836fb6008d15520fd57d047008153ead01149f4d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,116674,0x93b7bd56294decd0093c900df3ab3dd20093d4577f1708bb3008f7c6161b41b082008fc81c633858db9008ff342d6ccbd7e73a85af41e06fc500b008934aac4aac7d7c0089a65f3d0d739a0009f12b88c9d589e300992dd5fd0f6b0e2009d23b35e686b8d1009731f31990108c0009b05169ccefbda50093dc1108f8d237f00976f7a8e8018e200091075242b23fb98009322413b0c77f120089ebf5dd52907300087d2d93cd735713007dc1ab4d890a62c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨241,117673,0x8fbb014026368ff008fcbc28101d64b800000000000000000008b90fa281d1c42f008be1fd89b9ee7880000000000000000000833c04cae6aecbe00857766c281a94c4009b1450e4ba1703600952c5cfbdbecf6a009923600f046b59e00932eb640f1e341a009704922aae7b68e008fd776c2538a7a7009377269acd78589008d0c1641869e732008f4d0f22ae3b942008718f074f4b1cef008513aa4d74147c6007b024cd901a72cc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,117774,0x8bd09e93b1ac7fd00000000000000000000000000000000000087d393d0f2cac0c0000000000000000000000000000000000007fe2052ab3c456c00971630313aa8ede00912c8cc562095d6009525b6ee5159df9008f2fda62995b3c30093089ca59ccd701008bde4133c19ccc9008f83ee5b99cfa7700891111e36594637008b681742491f94d008302098deba369000812d1a7cc38cc290075dc19d95fca1e6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117747,0x931c015d0c91ecf008d30e42d43bf83c00912be3078934517008b344d324e13d11008f0dd18b35ac37f0087e3288755a9e4f008b868ed9d7eb250008505726cd7d27110087582d9fcceefd6007d685da1c25e1a2007d0d2a18520a28a007148dfd8bcb29ed⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118408,0x83ba9d82e90a6860083cafbbc78226500083d5e814e464969007f8539e82e3d670007fcc8af4427042d007ff4dc0a4a357310075e76132ed378280079497921276d4e20079b17fa008f5a98008f20eb6fe4b986400893571134d30f19008d2e6406d448462008735367d3d7c0a2008b0b6e14b3c10390083dd23e8bbf0103008774e862fcb3439008107192ba51661b0083281ea75e0d0fb0079f379e5043f4910077c557d0ef96efe006dc7f96f923b9c3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118756,0x7fc2289f5739adc007fd2651ba13262200000000000000000007ba18da00bc35ec007befd5b4312b5ca00000000000000000007359657eaaa31a000759b309730f8beb008b1e9c740651ef200853294b162ab31400892bb8a36bd09f400833297862b1512a00870acadd2b04c3c007fdd956e555346200837fc2c20536e1a007d11a81b668c2ee007f59237f60d6b61007727e032c7fd2520075159c60e9ed507006b0fe7357beee10⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118168,0x7bd3f57e8d8e5b300000000000000000000000000000000000077dc83a03dcb0250000000000000000000000000000000000006fb1220b48c529900871a8cb649f746200812e68f5db1935f0085292fa80440cd7007f30c2868c54d2d00830b9c0f499f39e007be12737b7c25ee007f893458ff40067007914cfaace4605c007b6fea09f21e16c007306817b5bcb958006f855c664af10ed005fcb8bac6b9bf3e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117716,0x8315b0135e91704007d29528912c5822008124d529fe6e329007b2c4ffe4ecc2c0007f076f5d59674d90077d6eef3e57d108007b7c8dc531cf2130073f9598272ae3d30077487d1d8532d4d006d02b39504fad500065837c7df67843b0057612a5639f99b5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118592,0x7384fd3542178f700739ac3516d0fb0a0073a71765b24d8af006f21405b630e405006f775755dd590f3006fa1b989a73456d006342f5e2b7fef10006787b93cde8094400690bfa3aa62c785007f0edc39df9209200792114310caa2c6007d1a094414771ba00771ef66f0b9d90f0079ebde59b7f3c950073af7de2b5681f700774bb2ecfb5173e006fbc802c3d3e96c0071d05a21fd9856c0069369c9d5ae5a2f005b7956e246aafa600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120151,0x6f64d3d1cad8468006f773ea1c505e1d00000000000000000006b069ab7631a668006b589ac11532e1b00000000000000000005de688fa2db838c006393eee126156d40079fc4187064949a00750db0cf5324599007904ed5aaaceda00073079942d142f860075bfd6a55084996006f8372ca6d8cb6400732d714c144bd4d006b8b224ba9440c5006dd19d90673f5500065405c63d405dd10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121130,0x6b4d5bed970f502000000000000000000000000000000000000670fcd20a30aed200000000000000000000000000000000000059f5b32393b21dc0075d0726d35a603b006feb26606de33510073d93babb021dbe006ddc61883dc96cf0071937741da21634006b5b05e1ba457e5006f1021528ff3dc80067591287f9bd68c0069b87a13984571f005fe2e48ceb787920000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121820,0x71a1ec982f8f089006bb8dac0d75e306006fa6f219a45de400069a82b14b8c3daa006d644a9f427226500672ec0a71e253af0069d2ef814741bda00630cd2ccf59e3f300655b9c64040b4a300572be2a14adcf760000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 28575010094550908758726949133583356977268403207081281518170

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
