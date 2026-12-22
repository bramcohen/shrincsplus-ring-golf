import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,35,27⟩
def factors := Factors.ofNum 5247 9686 5916

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53034380049d1d00d53034380049d1d00d53034380049d1d00d73034380049d1d00d73034380049d1d00d73034380049d1d00d93034380049d1d00d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨497,65538,0xd5c1c2bc58b685100d5c2811fcd229eb0000000000000000000d7223700321775400d724cb0c370e2e60000000000000000000d73e173237a45c000d751e707b46a9f000d9061deacf4183500d3fd8f8247278c300d95ddb1d690ccc200d55431f8fc9898400d9d246d62c1a71a00d5c302d5aa58c1d00db35899980df66900d7266de3ccac02800db91b901cca27c000d75e0708e0842f300dba01a7c038349500cff58097f149be10000000000000000000d907a1464b8466b00d90811d467602ef0000000000000000000d9540803a69733d00d957146f9cb5abd0000000000000000000d973d404913ad6400d98b40d14d3281b00d7521f9b6766afa00d72adbf0b6d548300d7c34415be3f03600d78ef331cdb7b1000d92c953dd5379e200d9085e83435f28500d98e877ad0b396500d95903a9e36cb8900db00d2bc8ddc4bf00d99996e8b006fb500d9ef3ba95d8af7600d1f31ca53bfcdf4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,65538,0xd7189179fd58e85000000000000000000000000000000000000d5ea052294692c4000000000000000000000000000000000000d39b585027a929600db1ae726d6bf8b700d703e873ceba2d900db32489ceed769700d71768428790da900db3d9724e8412d600d7197dadfd15c7100db2ec4b6bb0b98c00d5f253e42b006c000d9c468b805eb83700d3eda941681961700d50e3a30aa6011d00cbdd47744a4abba000000000000000000000000000000000000d948e20b93a92d2000000000000000000000000000000000000d91eefd731df5c3000000000000000000000000000000000000d5ddeab9b076c3e00d97163cbeee2a2400d930e0cd733ce0500d9908131820c17f00d947ab449a73b0d00d9a001f3003a57400d949f9534f19cdd00d98db2289b8fd3600d923d926743e56d00d928d0bef57cb1d00d71f9f66f82bb9800d34fc27a9037c5e00cf0eba38e78905c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨495,69665,0xd9731ab75e1a37300d920db443f0138e00d954327a1e7b69400d90375d934d8b4100d91ff57fae01ff800d79d2f61bb31b8100d7ab07f9a3389b700d70ab8d8c89acd800d5c78078eadafb400d359ee94ec9f49f00cf4327751a1119c00c95f00f7984ae57⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,77620,0xd55d6c98b37875400d564bc155865e8300d5698938f1ed46e00d33cc4e11317a2b00d3627c371ba2eb800d377f9b1ac0a45044cb68750128646f400cf1b636ad87842c00cf86795a7adb23900db938b7c06ad71d00d752cbf8239448300db480e4752d1e0800d70cda50dca4e2900d9e143983050a9a00d56ccea06c4300000d92c8e093a8194300d3859cbc34e3df700d7021853f118df600cfc802e91470dbf00cdbc115c263223600c5481b5804fc06700d55e2ff14cd2f8200d5657f6df1c06b200d56a4c918b47c9d00d33db67e36f11e600d3636dd43f7c67400d378eb4ecfe3c0a44cb72ebbe11b806c00cf1cf50a8d3b34700cf880afa2f9e15600db0c237de84632400d7536d6b9b9e32500d9b5e63e5efece700d70d5e6fdfcb66800d9426d8eb7f09a300d56d91f9059d82e00d7954070408d2d100d3868e5958bd5b100d55ef9d1f3768c200cfc99488c933cda00cd20cf7c95af7fe00c54d60237573467⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨583,83246,0xd307f36304de93500d30d62a79f84ed30000000000000000000cfbedec62a8baef00cff16cdd265f3c80000000000000000000c90f7c1b152632600cb58eefd702661a00d96ec9d96eb1f4800d52be3b57222cdc00d9156e7efeb6f3d00d3b95e7c10b939d00d77759b21b86c8800d311263004e57b400d5aff0e83d6e27200d10971a6f3c3b1d00d3570bff62f105f00cd0396aa9c1ab1000c9e04557138c64c00c16f03e5dc2b4e50000000000000000000d30920c78bcbed700d30e924e5f6d23b0000000000000000000cfc14a940bbec5500cff3ec09d351d800000000000000000000c915047f3a13a4500cb5bb84fd2b1afb00d7e9cf846de90f200d52d11c8bf674fd00d7744ce7489e41500d3bb2a972c2929200d5f97e425bf7ba600d3125760b53b1df00d5248a85a64191d00d10ab762a08488300d1d3df8e33aebaf00cd05212ea4b7d9000c9495d86a43a2f300c16ee9ac0c8470f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨621,86861,0xcf6de42be635872000000000000000000000000000000000000cd2c5551c6e8c7a000000000000000000000000000000000000c5b8b4e911df43000d71b9579773d91d00d1c80f7f93cdb9d00d59a5399c161b1400d14025a8850eda300d5072942b55196d00cf74356be20653e00d31bbbdb3ba0abd00cd49d91e5026d2200cf9658c500ac43d00c7e1f7ae505aeb300c70de458a8119f100bd56ea6fcab5c2e000000000000000000000000000000000000cf7055c8ed91932000000000000000000000000000000000000cd2e96a5765b32e000000000000000000000000000000000000c5bff3f58ebc90d00d57bd4bf9758b1500d1cad9bfa79d32400d5143e4571b037c00d1422920d2afd4a00d363a7100528bcc00cf76acae326d37400d181e65f19fe0e400cd4c312a1c0705700cf16ab4e55f595400c7e6227d858a9a400c5759bc6caa66e500bd5259df74288f6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨676,89726,0xd3088427c5d4c2600cf3b636a141ad1900d1733aeb5c4532700cda95ba3b17e8cf00cfc6c5fae00824c00cbd02289f0a02eb00cdca11b4e0d814800c96cc07afb7623900cb1e43910910f6c00c35b876ab13518300c16a35f35700a0a00b7eff9d909ef039⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨556,92718,0xc7e3ef620d7a76100c7f45be7182976100c7ff254f9cee9ad00c51545d33533e5c00c548d9d6f2e44cc00c5663d4e9994c5344bbc55ec3554b64500bf2f7dbc18023f400bf9b123a84fd11a00cff7c7dd4fc52fc00cb8a8bc84ab86f600cf5233c32f76d3500c9fd21130b8ba4700cd85c85cfdd33a300c9033f51e9f4fd600cb655336d8331fa00c578e36dfde627000c77368a9381744800bfdce93d730b87100bdbf451f2168e6500b5413e305aa641400c7e81a66cbee58700c7f886ebd69d58700c901a82a2db13ea00c518e2bec786ee800c54c76c2853755600c569da3a2be7cdd44bbe890ee6680cb300bf3555cd3a9022400bfa0ea4ba78af4a00cfe244c7da7340700cb8d49a2d0193f500cf45ed8e8c713a500cb006321911772500cd79c859d7a3f5400c90554d4492eeea00cb5e6f50b83a83400c57c805990392fd00c777b481e2a095900bfe2c14e95996a200bdbe2caca08aea800b549a427d6c4a1a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨546,95206,0xc50885cf4bb50eb00c511403ddaf858b0000000000000000000c13735df337f05200c16fd896c0d5c7d0000000000000000000b95c3f0c930c5fc00bb8024b2a4e22f600cd23419cc56b3c900c7c33898f9a1c2000cb7cba0cfef0a7c00c71b0b00b53d75d00c9aae11422a1c6b00c51755c09da413400c7840d2fa23dce800c195acdcf8ddc3800c3bbe0f9ff85d9200bd195dfadd385b800bb17d4677b5a09c00b17e88f513508cc0000000000000000000c512d1121a2932400c51b97d706cd1030000000000000000000c148b19ef791e6f00c1819e7d403e23d0000000000000000044b9bb0266897804a00bba285b0302489c00cfea00726f61d9700c7d194f5ce4dfc500cf404320de93bfa00c72464d617b8aed00cd6715c54801c5700c521b5c18f4c07e00cb466c7789a1adc00c1a7a1d13b0ffff00c77562874b893f500bd2b1b7c74b5c6b00bdd6c727d8560a400b1b9fb8a800c30b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1217,96350,0xc126c5d3be1afe0000000000000000000000000000000000000bd7c4c813424e70000000000000000000000000000000000000b713be3e5a1c58b00c941a3bd6df524200c3efcaec97b5c4c00c7a01bef8a21dc700c334080a291cec900c5cf72a6037a54b00c12e68534fbcd7100c3a73e399e7c76f00bdb4cae8108fc8500bff3473086771ff00b910c38f5823f8400b730d7b26eff3f500ad752fc4b51cf62000000000000000000000000000000000000c13ce3abc6d6155000000000000000000000000000000000000bda44f75544fc41000000000000000000000000000000000000b77780c92fa1f9f00cd0e8f146076ad800c506deba0a4753800cb5e067fc759ebd00c347cfc21b2b53700c985d898d5fcef300c144b496a28e33e00c76406bfc7e902b00bddde6cb08eb1da00c3a3fc6a399c44d00b93fc644b80d89700bb006df1008e85f00af07a09945c95b6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1369,96786,0xc92604319dd96cb00c126b52f008a13100c77a967c37abffe00bf6f168df00f60400c5a2badae3822c200bd6aa14eb3f00c200c37809853fe0f5100bb02daea3294ed900bfa4acb455e2c3900b52e21889eea28e00b5f19c81d82f14c00a9f32542fce057c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨796,116334,0xbb58953f4917b1c00bb6611f388f128b00bb6eed96aed3beb00b74bc9b959516a000b787da93e097e5400b7aa14195bf3aa644af17c36b89c6c6b00b1524aee1bfa66100b1ca19defcd848b00c57eda1426f65df00bfc68111dc060a700c39a3b3b486ef4d00bdd23c2d69bab8e00c176693b954f6bf00bb74f683c3e87ff00bf14fd3ed5970fd00b7bfcbd8abfc1a600b9f94ad661c671900b309b65eff040bc00b12984098f5fa6c00a72d0d99fe0be9b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,113716,0xb76bfb5641402da00b779186e00aa0090000000000000000000b37923ba5a36d1c00b3bbcebe33222d70000000000000000000ab7883ae4b95bc300ad9e3ff850a47da00c178a8bf34a46f900bbbb2284e94016100bf9ceddce9249ed00b9d1f6f7dadd40300bd84b428f3517f200b782416b0fc0d5800bb2e57ab9ed840200b3e8506607e7ab400b733cdbfc46b56f00af32995a519f2a400ad3e2657d37fe2100a34af8cbcab089d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,112041,0xb393f34eb92885d000000000000000000000000000000000000afcce429bef9538000000000000000000000000000000000000a91c455566cdcee00bd837b381fa386100b7c79cddaebb2f600bbafd39c0eb126100b5e80f9f157d5ae00b99fa2168a6286100b39ee4eb211248900b74b8e15887cf9600b107f88d2c91dbc00b359aea4713dd4600ab1f5ee269d429300a95c5bc75e3bed2009f350f834e7a169⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨346,111326,0xb99ee8bdb993da400b3e580d1e68344a00b7d0db2755ab56700b3054fe86622d8c00b5c02e38be398ea00afbb0286438da1d00b35fd94a6c42f3a00ad0a01c738c7e7000af565d719146eca00a5ab141b1cdb02b00a54c877db756f050099e1b5f7f3fa24f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,112158,0xaba6d533de962e100abb6825a9fc17ee00abc0ce13b92ab7600a78e90379451c6b00a7d9cb1d7b95cb800a902544948e38ce449f0f7fe9a2d226600a16ebf5485b6aea00a1f2f3db952bbed00b5c1c09bc1c2d4800b1042770c0deeab00b3f22cf5222fd8c00af13ee854db9deb00b1d574890593fc100abc7d1c70a54d7600af600db996c49f200a90fedf7b122d8f00ab31627009f581200a321ee7ec2168a300a12e48b337044d3009738027491821f8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,113217,0xa7be4183408642f00a7ce03a5b6a61a00000000000000000000a3b88700f3be05400a505550dcd8cca100000000000000000009b9605f7cb0eb8c009dc7c030138e25800b1dcf2febdca05400ad10bf996fdcd8100b105f9f9624b07f00ab1f1caaad900b600adebffb9a546bd900a7d9034932421ba00ab779165ee4132200a520c57b915f43e00a76a78f8ffea807009f510664156f65e009d696474f4db66200936ba09c5887247⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,113479,0xa3e82f309bb6c61000000000000000000000000000000000000a109bf17bbd97f5000000000000000000000000000000000000993ae66470b028500adf8ebf9fd7c71800a91ea23ec5ee40f00ad1537dab475eab00a72e157aeff1bb400ab0598165b2cb9f00a3f579953ed91cc00a79510be98a562000a1326fe673a013300a39431d1082cc9b009b3f2a1fa1f66d3009994ac4a3df8db5008f597ff4b14eee3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113624,0xab0e27f27aaef8700a53071b6edbf06400a9282b80596191e00a3404a2522ea95800a7166efc4e99b9e00a107f4de5b18bb600a3a853da38120e5009d31b3012f54bc7009f8fe4f8fffa1750095de0fdc7c43a9700957500f90d617a2008b00c94f84979df⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114403,0x9bf86292bd95b64009d052277e0a006d009d0b1a272d2078b0097db41bc3043a900099175279ed7f6ec00992ee47ce498fc1008f575e63ec834b50091bf1fd9b8ae2810093248ff5fc0bc5f00a71ed9a8c500e3f00a14256a93701f0500a5375142735a56e009f4eb2eeadca4be00a31f510cc89b738009d0f0dd56f3f8de009fa5c10ccdd19bf00993db4921e28bc4009b696aa10f008c4009350534b5721f2e00914c177a131558d008767de167246c35⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114845,0x990a1c6657b58e60099133699f14eae100000000000000000009509470ba63ee17009537cfc5d7c0aa600000000000000000008bf6d73b7d78018008f1d55fd5cb8beb00a3282205cb5ecd8009d4c38a0be085b300a140cc20061a9ad009b58d586a669bfa009f29960560c45010099197acb5dd8fb6009bc1b60262460ef00955663f05b9e0d90097b1e83c6b6f366008f96031f55d8553008d9fe086f8be5190083b4b49237d850a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114337,0x951d956741e77cc0000000000000000000000000000000000009136de0cce3ae120000000000000000000000000000000000008941a375cd4d7d6009f2e88b27536a8c00995384283e072c4009d49684345f03e7009762da4b73a8094009b34c9a68a914230095252f1eb7fd05e0097dbac3c262d58f009165859b187b7140093d9b064866d346008b7119406faaadd00892eb1bb50f99b20079b26518b9ce039⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113977,0x9b32cb7ba8ef1bf00955856c2817c89600994ea26b7b081b00093685806fcacd82009738eae21fb7a7b0091272454ee8e6b00093d8caa44ec56f9008d4f90b27a99ec0008faff6f2df7e872008582629d70a1854007f5cc2169090c4d007175b34ac734793⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114936,0x8bf53ff64bdad6f008d08455eb4a1043008d0fff568bb2a4600878a8979d3259740087fcde60d06c1f800891a9400f7b27bc007be44465f8bbc2c008124c4df75ee9250081907a53364a040009733fb94bada8e30091586c02763694600954b512e187b89a008f61c92237dc5ee00932bddabaad2092008d154315de55bcd008fa6628500282eb00892c5ba89a79254008b3aa15f96859090081d02792b968e2c00757eb7264bdd2e300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116585,0x87d5a2a3a503df70087ed13bc3d36f8d0000000000000000000836f5a6745f66f40083dd1f75f437dd10000000000000000000776cc5442cbae39007d2de4efad544a400932859ab625f69f008d4962e34407ff9009139f0876bb64f4008b4ca22897ce4b5008f172098241555b0087fc9deef5a6f8a008b8789620cc2366008510638fa0ece1f0087407d5c95a44f2007ddec3160048a200000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117632,0x83bf2cc83282c1c0000000000000000000000000000000000007f825986c9496c4000000000000000000000000000000000000737823d82fb8dec008f14f1554708c090089329fb4d0053b2008d22e42ee0bdb27008732fef3663445a008b00b07e60bb9520083d0d76bb8315dc00876844e0a27878a007fe545160020db5008332c29b97fe2d3007968e85df4337f40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118371,0x89fccaa1c48b7ef008518e487a2c223200890937a21c0c680008316c2682a9e53d0085cdfacd8fc12f0007f9d0b36dd01cbf00833a48b2d4d3dc1007b812359710fba6007de7bcff6310171006fc1aab0804bcfc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 228037225112323761577446520931166588529103160326689045667279290

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
