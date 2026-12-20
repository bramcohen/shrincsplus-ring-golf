import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,28⟩
def factors := Factors.ofNum 4257 5089 4409

private def p28 : Recipe := ⟨0,65537,0xcf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨34,65538,0xd7135dd820ba40300d71412d37bafed100d71489b097961e300d7530cdafae3ae800d758b34c686800f00d75beb7645a353000d73153b4b78a56e00d75ee7e0f78c1c400d777a4caf2ea4c300d94db62fbde818600d54382cfe9e4f2000d9b80e0338b963800d5aa3f45169c07100db1feb23f33d46900d714daabbd835a600db739f8e021782a00d75df67255f86cc00dbcc983f226dba400d786c896be1cf0c00dbbe4d3975615c500d1cc2f6d44eb94c00d70fcbbffbdec2500d71080bb56d46f200d710f79872baa0500d74e5dd317d6f1300d7540444855b43a00d7573c6e629695b00d72b4a8254a697900d758deae94a85cf00d7719b9890068cd00d5c49601956097000d53f7b24799841600d72a75e870b218c00d5a4dcf74b10d3200d7868b3dc46ccb000d711489398a7dc800d7f7b1184178c3d00d759476a72ebaf700d93622fd92d12de00d780bf645b3931600d918b4b2b271ba500d18fc0a85fc4d07⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨54,65538,0xd755842141c051f00d7572cee893c8140000000000000000000d72438dc40e341600d72bf5b7e29bcfd0000000000000000000d3b3b520c836c4700d51e4b1ffcf7e5500db629bf68d0b5ee00d7448edd17e6cf400db7bb5f2f3c9bad00d75907dcd5c532c00db85ea1a46ff79400d7584f1aac7820000db7283efa19dc9d00d730ebf3c5eb76700db1d269694dc29400d54d52d25d9fb8f00d730ca14913b2b300cf9a70bc1b17f480000000000000000000d74aa3e56cc913d00d74c4769d9531da0000000000000000000d717e3f1829cd6100d71f88c5059e1e70000000000000000000d37c13b588666a800d5018c712995ffe00d7e6e403eae6d0c00d73bf0a433f6f1a00d9051177fc2a6d700d74f523885527c500d90c885c34eeefb00d74d65fc4b9a8a000d7ff9fd929faef700d7246fc0fec195800d7893039cb06e7500d530027f420758400d3930d4120d61fe00cd9d7f4270051c3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,69798,0xd5d911ed9a17d3e000000000000000000000000000000000000d53e0331ef76327000000000000000000000000000000000000d1b316b9d1af17d00db705080667944e00d741e38d538c4f000db52d8445887f0700d723b5d09a88abe00db22dec4eb71b2000d5dc17030c91d7000d9bf543d01862d400d5483928c424d8000d90bb21e543a9dc00d314b00233515fa00d3e5e8040b9597000cba6a32019ee5d8000000000000000000000000000000000000d5b57f53f670010000000000000000000000000000000000000d51a4461b8968d4000000000000000000000000000000000000d13921a54bf0c8500d7fe6e70625e5bf00d73137cfe8dd65a00d7d6f87d1fadb2b00d71258ed8bcbfec00d7955d35989280200d5b86d6df4ff62f00d738cdd9bb461e600d524216af035f9100d5762e840caec0800d1a9201e9c3417200d142fb8b153438d00c9c22e98afdb890⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨168,77054,0xd75216f46e89d8e00d5733aaf9c442c000d71bafa242edbe300d52a7dd67eba0c300d5b5aebab08183400d39f8d7668c96c800d52ad7d13c1f1f600d1cf9f660de37b900d33253f5038197500cf004dc7771c0cf00cd769b36e1b12e800c5f3e86386dcbdd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨395,82375,0xd13b78099971fdf00d142d23f6f6bf3b00d147a66dff8f97700cf0a564b77912e800cf2b1ddcd7bd96500cf3dcb43787b3e900c7a17bdfc46a33000c9f51b53b643edd00cb49e4df9b0880400d7ad4f914f196c700d3604f6f9c367a000d7487af74e6b1e100d3067b1b1486f3e00d5c2aa6b964f46100d14af0a1d2af8ef00d506cc11f29295800cf49a55e7de8c6d00d1a8b834799f5ad00cb7a7380c462b6000cb3b57fe729ece500c1f8410d1c4232800d139157e4e1d63800d1406fb4241759300d14543e2b43afcf00cf07a44ef7942af00cf286be057c092b00cf3b1946f87e3ae00c7912217cdc716700c9ecee6fbaf25f800cb45ce6d9d5fb9200d52cfb59e6f408200d35dfb3f00fb55600d3cec886ff55cb400d304b94ec6eb86800d33eaa15241284400d1488e16875af4800d17614d3111ffe700cf46f361fdebc3300cf3119784728f8700cb765d0ec6b9eed00c7aa9658e4d6b9500c1e40b550f50833⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨452,85982,0xcdd4e16379d8fbc00cddefb0028c83760000000000000000000cb89d82c8989d3000cbb5103009f528f0000000000000000000c56af8702a692cf00c75f02c163719da00d56039372afbf4800d11c4df2f3b0bfb00d5023780f37813d00cf9548e9635c02b00d3529e1cfa24c5000cde5fc1535e25ff00d17ca813420c04f00cbd1b08d940b47000cf2ff928195ba3300c7e7c2b2bfb7b3100c76f7c0e4e3465200bf3ee02d1a890110000000000000000000cdcccbdb3057a0b00cdd6d7597669b1b0000000000000000000cb80519735d965a00cbab5249add97d90000000000000000000c54b9203d68c39500c74e0d388deb6f500d1ef597bd80393200d11851081cc5d5c00d16cf0c673af81500cf8f496c64db14200cfe0290f019e4f400cdddced00a68bd300cf0f5b80b07bad000cbc7cf8d2283b2e00cbb4038c5c9662400c7d607e63ff758e00c3fc699da047a1500bf085c13cae3c11⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,88069,0xcb50a0376fa35b6000000000000000000000000000000000000c91e913534182de000000000000000000000000000000000000c341a0003518bac00d3089c6af29f00e00cda7472a1188a5800d17b001af1c40d300cd2670490fe962400cfe3e6bbd8a26ca00cb5653547a4dd4700cf0774b503713d400c93819888f8012500cb8e7eee2c634a700c5118ddcb9e288700c3cfbe82dbb8bf300bb606dfb1e62355000000000000000000000000000000000000cb463c24102c2cc000000000000000000000000000000000000c91232c4f90077b000000000000000000000000000000000000c31a399d305390200cf74bd943796dd200cd9d356455d1bd800cf0c498d581239c00cd1ecdb50432c5f00cd57ad0d5ea8f5300cb4bdc25bd805c800cb78512c77cd1f700c92b69355b3b12f00c91e7748e97a8f800c3f75402c228b8000c14258adf52491a00bb15cb4e1daf368⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨414,89764,0xcd093137787e2b700cb1f7ce15d6b48d00cb7654ed249db9b00c985624dfd91b7600c9d22a1ca4ed37300c7b061471fbd2b900c7e81618370684c00c56696bcaf6bdca00c55455b1745e96700bfce0bd4527a20800bd867ae3b09fc3b00b5f5d17de646939⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91784,0xc3f0458a91a9d9600c3ff926602b872700c504cf706a93db500c141e124ccff7e000c174960e3f3582600c1917a66f3b8e658ab98c1b32931747500bbc240f7b59673c00bd28a448444a49f00cbe29791560172e00c77b69baa8552b100cb48b2b5871967a00c5f27700af4e46300c98580d4a17141c00c5083bbee93ec8e00c779568ebb52fa200c1a3cfdbc1df40f00c3c8f5027f6e1f700bd5468cead62fd900bbba3e5dbc02bd900b37b8385207333900c3fb3e3b64c41ef00c505458b6ae95bf00c50a4bc8d420fe200c14be6c7b08ffbb00c17e9bb122c600200c19b8009d7496418ab9c81e889137fb100bbd6a9efdfe6c0f00bd32d8c4597270900cdf507ebdb92b1100c78285d1762a0dc00cd5541c986aad8100c5fbea9a7851df900cb9462a8c13c5d900c50db81752cbebb00c987c1655f6b3db00c1add57ea56fbeb00c5da6a9effdc8cb00bd5e9d4ac28b24200bdcb240fc0d9b8500b39b59dd26fc701⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨624,93331,0xc130701b13d763b00c139182f086a9910000000000000000000bda0da3d72872ff00bddc7b9f7d83e040000000000000000000b759ac8fe53012100b941d80ad9f5b3500c92dba7506373d800c3d7343a785aefd00c794aaaf631156100c330bf9329f4b0600c5d9a7e824b908900c13f1ec803ab53b00c3ceb9ad5a2e8ce00bf02171c1d43f0700c131f3f4bb8fde700b9bcf88b478b1d500b93c59293c9683800aff4623ab54dd170000000000000000000c13f2dfa56d78e700c147f687fe1807d0000000000000000000bdbd56c8ee9991a00bdf9c5db2d6d15f0000000000000000000b7a56766ba7e5a300b967d22422a6ee200cb3941bccedc09d00c3e9cbc8684707700c9a420d4e69257c00c33d5d8a3da98e100c7ebc0da7b603a700c14e13410a6e6f700c5e067b581c8a4200bf10fd7cd3ad48a00c33da48eed5a75b00b9e4df1e9ef065400bb486f7157ef23b00b13e74a35971b66⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨704,93702,0xbd7f800468cf8aa000000000000000000000000000000000000bb1e1b415964c3e000000000000000000000000000000000000b52f4c29ad90c5700c571372c1120ef200c11fd1bb6c0453b00c3ee2dd866d9d9300bf740ed2e5fd5aa00c32207d883e9ff100bd87bc365cf622e00c11e9bd5bd9570200bb3e1d96790154900bd838f55e9d0ec900b5f7fff4aebd40800b592c521605d34c00ad1f88cc7b19b93000000000000000000000000000000000000bd9ebbf5a9beca9000000000000000000000000000000000000bb3dc5b4d4b4738000000000000000000000000000000000000b5821da98e9092500c77f528fb82879400c132804b24d221f00c70087c469c3ee000bf8dfcd84f7591d00c52d1cb541b447e00bda7408320264e100c3298f3a003bcdd00bb5ecb5fa6727da00bf925e27ea27f0000b7290a8e0fa5fe500b7a228b98ed3c4500ad8d12ec4989b17⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨779,93675,0xc3d50c67768f78600bd829afeadacfc300c339ebeea42b7fa00bbf7c324c5573c900c16fd4ec0f4d73800bb0c78c176a2bfa00bf6794f750b5c3d00b7b461e21b6bd1600bbd2ce80a0db10f00b34d13addda545500b3dd6fcf626158800a9bd9c81577500b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨480,98421,0xb765c33483b0a3100b7706d737a5cf7a00b7776e99399aba300b3d3a9e6ab173ba00b50b2899d8d40cf00b51e25d1a95d5358aad64447d5714a9d00af60fa5d59bfa9e00afcc2315f156a0e00bfbf3234128086400bb32e299a17d9f600bf1ceb8b059251200b979cf2a20a9b4f00bd3e55cb72710fc00b77c3442049dc8700bb2922886e7578e00b52a3292d9b151300b77380c360d7a6400b106dc11d51ad5d00afabe48c6682a3900a7503115bbb07da⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨328,99292,0xb3d379e659be1b200b3dfd167c8bf9e50000000000000000000b143341ab24dac100b16c2e6ff98cbb30000000000000000000ab20a46aae9569f00abfbd2cc496814400bd2488d96f1aa6e00b78b6afdad8466800bb7225e8efe5fda00b5e4243c78a760f00b99d5acdf84d1c500b3e867ae09c3a9100b7888bfcd02a6f400b18767e645f517b00b505fa117e2ffcd00ad5ba24e716881100ad24edbd974afee00a3aceb48988d1b7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99434,0xb13938bed300b2e000000000000000000000000000000000000adce1ab8a21c146000000000000000000000000000000000000a7f5b429557eed000b97f9c7f6dc91af00b501100947bd4df00b7e561d4d841d6c00b33b1ecc230436600b70fe584fa1c3bf00b13f5b03c9610ed00b503723f58928e900adfbf780bbb45ff00b1592db5f431af400a991b4ca03a784700a9787a10263ee89009ff2ddb2d9675c4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99806,0xb5fd5fdcb1fba7800b151b0ff413e89700b540aceee01cf3600af9b950992ff33800b3640117558b3fd00ad9ba20399b80ed00b14c2e0faf3ca5a00ab38615a963005100ada11615e163c5c00a5a64237a169e9f00a5bd21b93066278009d078443c25e9da⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨326,101064,0xa9e480abea09dbb00a9f311958415b8800a9fca2a08b4a2a800a72e0a6f3c937da00a75a36991e5e74f00a77361d5e10ad9e8a9fa62bf92a7fef300a1ad58b81728f4b00a31807a4d44c4b100b3520b8a1dbe0d200adb90fbfadec07500b1a32a0c4f7f91700ad0810d32110b7000afc6bd59890527d00ab019392672370200ad99a73abf1da1b00a7835a7b9b6e1c800a9e5640891a202e00a340075440a7fda00a30ba5e4c4e9aae00998de99a896c8f1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨299,102058,0xa737e078c5ed52b00a74041dd37916c60000000000000000000a39cf3986a90a2600a3d2a1f78bcdb6800000000000000000009d65c7478675817009f39890a92f60ad00afb413ccf49c50100ab191e66a9cd07600af0c30da3a1e9d400a94e4aa9dd8d2b300ad224c488fb1a4300a74616baf52e81f00ab0a07f0d0d1c9200a3f650cfb4d412b00a75432db4c1d535009fabbe534e44b40009f7836acd22d737009708c0cbce1ba65⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨357,102219,0xa39d8f9d7cb0d48000000000000000000000000000000000000a126d55fcca4f5f0000000000000000000000000000000000009b3beb63118d12b00ad19e8c18b335dc00a7689c841b992c300ab5ace26e5990db00a5ad821e307307f00a979133d9db257600a3a5cdbbe2a549300a75ca99a7a0ec9800a1449b952c797c800a3c180fea0fede9009bf58f4c0cfa16b009beb482c5cf396600933a0db28132811⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102449,0xa971ac16d63fc1b00a3d46263e021a8300a7c56b89f8c7b4e00a315fb8eaf839f700a5ea1cceb3b29df00a10e91d1c596d0300a3bd8c197c3b2fd009d9059d5f0a2c0200a111a6c9197812b00990c2d39041f7ea00992616a60b1ba8d008f37e89e780511d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103169,0x9d4188c6d96d05b009d4ab34f97d16bf009d50d145141412c009992070c9807dbf0099c8a175654acc10099e77fbe051cb970093153184530a0360095251bfb78786b200957285d709d4d7c00a5df2600ad49ae700a12eb240be08c3300a5231830114c8fd009f63265892e3b7b00a335f0d800da0d1009d54de4c00b381000a112a6fc5662e870099fae5f17ffc63a009d435de1e774dc10095a39f39a35f323009550dfe51ef16cb008bd91b66f1edc69⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103444,0x99a068568e51b730099ab25b53384f5f000000000000000000097162a1eee98a280097381951facfcd100000000000000000008fe5169fa683fd90091b1b5287c3fe3e00a32e76df02078b6009d7dbb4cbe5b20b00a16f523af9628dc009bc05b64aabe841009f89a126579c7990099b2810456c447f009d6624e4433d41000974e4c7bdf0131f0099ca6d6d16db8bd00932060cee53bf830091e05340e8fc0700089431253110a2b6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102905,0x970a5a7206c36c90000000000000000000000000000000000009378bb9f927a38f0000000000000000000000000000000000008d5d7f594a2dfb4009f74e80dbffbfeb0099d6e44d1efb0ce009dc7132e1c9584c0099163d05eec45ae009beb60c3992fd7700970f9875bf8bcbd0099c339ec9b07b0000939ed0b8697836100971f83563a145c5008f33cb2c024f0d6008db005d9b27a25000816c54e04ba0137⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102856,0x9bbd9f6544eb32e0097191724b8de275009b0f5de315f667300954b0b0d826e28b009922357af124cf600933d4f40e7ccd3d009702a046b13a172008fc3250250c0a30009329d8d294aaea40089b869fcad17294008701a7af20e8432007b0aaef5f178ded⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104199,0x8f38822848fd9e2008f472dedee2288e008f4f7c75b11dcda008b387be23079473008b8556e7cc4b699008bab2d49a2ee9dc008122b6c362d70b7008551635136738ff0085cc28679558cc10099040a04ad42187009346449e06112c1009736a06c6c66b67009176fa5032357ff00953f835df639610008f55256f31c843a0093086c9d4433e57008bc314ad60fff39008f015d802a77e6e00870a5e8a2e67c4d007df18fc815f9aa800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106212,0x8b49cc8d036429e008b57862d141d5e80000000000000000000874c086ee4d7084008799c64aabaaddb00000000000000000007bb5f4c2cbf953200815be7676c4224100951e2366766cc31008f64262d698dc0b00934ec6e948c36e7008d9013bcbcda7480091500644eec7c7a008b60a4b6aa4cc8b008f1254b7fe219480087c9c019de368e4008b1b6ce18fb8ce20083130dd6f43bd3f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107537,0x875c5038800bd45000000000000000000000000000000000000837820559176bfc00000000000000000000000000000000000077c39b4d1c0c19200912dffaf1f8a168008b75eca90891ab9008f5cfd8e94f072600899eade4a44be69008d59b9b2e3b8c0d008767a1d640a6544008b173598533a0030083c1faf6e67dfd600871e3cfb365da19007d9fe9413b0e9940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108640,0x8d35ef9f61ca26900877e1721eca0340008b61b8955532f6f0085a184d388aa1b1008956e6cd4d021e400835e7d4eea12d9a00870831e451dbeaa007f843eedc80f7a40081d655c226c51d200750df15406af0630000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3625014534615222465893374804587162180075154201689928136572812957

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
